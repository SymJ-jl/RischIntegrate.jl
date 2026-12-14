# ---------------------------------------------------------------------------
# The answer check of `domain = :complex`: F′ = f numerically, as a holomorphic derivative. Real mode checks every
# answer by differentiation; several complex routes build their answers by construction only, so the result of
# every complex call is checked here (with `verify`). At points z off the real axis, with the parameters at generic
# real values, the central differences with steps h and i h are compared: when they disagree the point is on or
# near a branch cut of F and is skipped; otherwise both must equal f(z). Two usable points at least, else refused.
# ---------------------------------------------------------------------------
const COMPLEX_CHECK_POINTS = (0.37 + 0.21im, -1.13 + 0.59im, 0.83 - 1.41im, -0.47 - 0.93im, 1.71 + 0.12im,
                              0.09 + 2.3im, -2.2 - 0.3im, 0.6 + 0.8im)

# special functions whose Julia methods are real-only or have another branch: their complex versions
# (Ei, Si, Ci, Shi, Chi: real mode's names for them in some answers)
complex_check_fn(n::Symbol) = n === :Ei ? complex_ei_n : n === :expinti ? complex_ei :
                              n in (:sinint, :Si) ? complex_sinint :
                              n in (:lambertw, :LambertW) ? complex_lambertw :
                              n in (:FresnelS, :fresnels) ? complex_fresnels : n in (:FresnelC, :fresnelc) ? complex_fresnelc :
                              n in (:cosint, :Ci) ? complex_cosint :
                              n in (:sinhint, :Shi) ? (z -> -im * complex_sinint(im * z)) :
                              n in (:coshint, :Chi) ? complex_coshint :
                              # (erfc, which Base has no function of: an Expr integrand's erfc was a Symbol, and the check
                              # refused every answer for it; 2026-12-13, samples 2928, 2929)
                              n === :erfc ? erfc : nothing
# (Chi z = γ + log z + ∫₀ᶻ (cosh t - 1)/t dt, principal log: Ci(i z) - iπ/2 for arg z ≤ π/2, and 2πi more for
# π/2 < arg z ≤ π, where i z crosses Ci's cut; 2026-12-08, off by 2πi there before, 6e-12 against quadrature now)
# (Ei(z), and Rubi's Ei(n, z) = Eₙ(z) = ∫₁^∞ e^(-z t)/tⁿ dt, step EN, by SpecialFunctions' expint(n, z), principal)
complex_ei_n(z) = complex_ei(ComplexF64(z))
function complex_ei_n(n, z)
    (iszero(imag(n)) && isinteger(real(n))) || throw(DomainError(n, "Ei(n, z): a non-integer order"))
    expint(Int(real(n)), ComplexF64(z))
end
# (FresnelS, FresnelC: entire, in their erf form, as step EF checks them)
complex_fresnels(z) = (1 + im) / 4 * (erf((1 + im) * sqrt(π) * z / 2) - im * erf((1 - im) * sqrt(π) * z / 2))
complex_fresnelc(z) = (1 - im) / 4 * (erf((1 + im) * sqrt(π) * z / 2) + im * erf((1 - im) * sqrt(π) * z / 2))
# (Lambert's W, principal branch, cut (-∞, -1/e]: Halley's iteration from several starts, the first value with
# w eʷ = z in the principal region |Im w| < π, Re w > -Im w cot(Im w); 200 000 random points, 2026-12-08)
function complex_lambertw(z)
    z = ComplexF64(z)
    iszero(z) && return z
    function halley(w)
        for _ in 1:100
            e = exp(w); f = w * e - z
            δ = f / (e * (w + 1) - (w + 2) * f / (2w + 2)); w -= δ
            (isfinite(w) && abs(δ) > 4eps() * (1 + abs(w))) || break
        end
        w
    end
    principal(w) = (v = imag(w); abs(v) < π && (abs(v) < 1e-12 ? real(w) >= -1 : real(w) > -v * cot(v) - 1e-9))
    L = log(z)
    for w0 in (-1 + sqrt(2 * (ℯ * z + 1)), log1p(z), L - log(L), z)
        w = halley(w0)
        (isfinite(w) && abs(w * exp(w) - z) <= 1e-12 * max(1, abs(z)) && principal(w)) && return w
    end
    throw(RischError("lambertw: no principal value found at $z"))
end
complex_coshint(z) = complex_cosint(ComplexF64(im * z)) - im * π / 2 + (real(z) < 0 && !signbit(imag(z)) ? 2π * im : 0)

# t at x = z (ComplexF64), parameters from LEAF_VALUES
function complex_check_value(t, xk::String, z)
    if safe_iscall(t) && !isempty(arguments(t))
        vs = ComplexF64[complex_check_value(s, xk, z) for s in arguments(t)]
        g = complex_check_fn(opname(operation(t)))
        return ComplexF64(g === nothing ? op_function(t)(vs...) : g(vs...))
    end
    term_value(t, xk, z)
end

# t at x = z in Complex{BigFloat} (the point retried when the Float64 difference fails: answers whose coefficients
# cancel heavily, 1/(1 + a)³ at a = -1.07 in ∫ 1/(exp(3 atanh(a + b x)) x³)); the special functions of
# complex_check_fn have no BigFloat methods and throw, as does any other function without one
function complex_check_big(t, xk::String, z::Complex{BigFloat}, pv)
    if safe_iscall(t) && !isempty(arguments(t))
        vs = Complex{BigFloat}[complex_check_big(s, xk, z, pv) for s in arguments(t)]
        complex_check_fn(opname(operation(t))) === nothing || throw(RischError("no BigFloat method"))
        return Complex{BigFloat}(op_function(t)(vs...))
    end
    s = string(t)
    s == xk && return z
    is_e_const(t) && return Complex{BigFloat}(big(ℯ))
    s in ("pi", "π") && return Complex{BigFloat}(big(π))
    is_imag_unit(t) && return Complex{BigFloat}(0, 1)
    r = leaf_rational(t)
    r === nothing || return Complex{BigFloat}(big(numerator(r)) / big(denominator(r)))
    g = leaf_gaussian(t)
    g === nothing || return Complex{BigFloat}(big(real(g)), big(imag(g)))
    haskey(pv, s) && return Complex{BigFloat}(pv[s])
    throw(RischError("cannot evaluate the leaf $t numerically"))
end
# real mode's RootSums (complex_real_first's ComplexRealRootSum) in Complex{BigFloat}: Σ α log W(α, x), principal
# logarithms, the roots α by numeric_roots in BigFloat (their coefficients are expanded polynomials in the parameters,
# powers of b c - a d up to the 12th in ∫ 1/(x^(7/2) (a + b x²) (c + d x²)³), whose Float64 values at the check's
# parameters were mostly roundoff: F′ was O(1) off, the answer exact; 2026-12-12, sample 395). Other complex terms
# (Ei, Si, …, the complex routes' RootSums) throw: no BigFloat method
complex_rootsum_big(rs::ComplexRealRootSum, z, pv) = rootsum_big(rs.rs, rs.var, z, pv)
# (real mode's answer with li2, polylog, …, one term of its own: in BigFloat as any Expr answer, the functions without a
# BigFloat method throwing; 2026-12-13, sample 1218: a polylog answer whose coefficients cancel to 10⁻⁴ in Float64
# passed as an Expr and failed once wrapped)
complex_rootsum_big(rs::ComplexSpecialTerm, z, pv) = complex_check_big(rs.t, rs.var, z, pv)
complex_rootsum_big(rs, z, pv) = throw(RischError("no BigFloat method"))
big_q(c::Q) = Complex{BigFloat}(big(numerator(c)) / big(denominator(c)))
big_q(c::QI) = Complex{BigFloat}(big(numerator(c.re)) / big(denominator(c.re)), big(numerator(c.im)) / big(denominator(c.im)))
big_q(c) = throw(RischError("no BigFloat method"))
big_coeff(c, xk, z, pv) = c === nothing ? zero(Complex{BigFloat}) :
    c isa Tuple ? big_coeff(c[1], xk, z, pv) + im * big_coeff(c[2], xk, z, pv) : complex_check_big(c, xk, z, pv)
function rootsum_big(rs::TermRootSum, xk::String, z, pv)
    pc = rs.pterms === nothing ? Complex{BigFloat}[big_q(c) for c in rs.poly.c] :
         Complex{BigFloat}[complex_check_big(t, xk, z, pv) for t in rs.pterms]
    vs = Complex{BigFloat}[big_coeff(c, xk, z, pv) for c in rs.coeffs]
    sum((α * log(foldr((v, acc) -> acc * α + v, vs; init = zero(α))) for α in numeric_roots(pc)); init = zero(z))
end
function rootsum_big(rs::RootSum, xk::String, z, pv)
    t = rs.arg === nothing ? z : complex_check_big(rs.arg, xk, z, pv)
    W(α) = foldr((c, acc) -> acc * t + foldr((q, a) -> a * α + big_q(q), c.c; init = zero(α)), rs.W; init = zero(α))
    sum((α * log(W(α)) for α in numeric_roots(Complex{BigFloat}[big_q(c) for c in rs.poly.c])); init = zero(z))
end
rootsum_big(rs, xk::String, z, pv) = throw(RischError("no BigFloat method"))
complex_check_big_value(F::ComplexIntegralWithRootSums, xk::String, z, pv) =
    complex_check_big(F.elementary, xk, z, pv) + sum((complex_rootsum_big(r, z, pv) for r in F.rootsums); init = zero(z))
complex_check_big_value(F, xk::String, z, pv) = complex_check_big(F, xk, z, pv)

# F′ = f at z in 256-bit arithmetic: the central difference with h = 10⁻³⁰ (error O(h²), roundoff 10⁻⁴⁷)
function complex_check_big_ok(f, F, xk::String, z, pv)
    try
        setprecision(BigFloat, 256) do
            zb = Complex{BigFloat}(z)
            h = big(10.0)^-30
            fv = complex_check_big(f, xk, zb, pv)
            d = (complex_check_big_value(F, xk, zb + h, pv) - complex_check_big_value(F, xk, zb - h, pv)) / (2h)
            isfinite(fv) && isfinite(d) && abs(d - fv) <= big(10.0)^-15 * max(1, abs(fv))
        end
    catch err
        (err isa InterruptException || err isa TimedOut) && rethrow()
        false
    end
end

# the parameters of f (leaves other than x and constants), each at a generic real value (times the sign signs[k] of
# the k-th parameter, when given)
function complex_check_params(f, xk::String; signs = nothing)
    names = String[]
    function walk(t)
        if safe_iscall(t) && !isempty(arguments(t))
            foreach(walk, arguments(t))
        else
            s = string(t)
            (s != xk && leaf_rational(t) === nothing && leaf_gaussian(t) === nothing && !is_e_const(t) &&
             !is_imag_unit(t) && !(s in ("pi", "π")) && !(s in names)) && push!(names, s)
        end
    end
    walk(f)
    sort!(names)
    Dict{String,ComplexF64}(n => ComplexF64((signs === nothing ? 1 : signs[mod1(k, length(signs))]) * (0.7 + 0.37k))
                            for (k, n) in enumerate(names))
end

# true when F′ = f at two usable points or more (see the header)
function complex_answer_ok(f, F, xk::String; signs = nothing, points = COMPLEX_CHECK_POINTS)
    pv = complex_check_params(f, xk; signs = signs)
    Base.ScopedValues.with(LEAF_VALUES => pv) do
        val(z) = F isa ComplexIntegralWithRootSums ? F(z) : complex_check_value(F, xk, z)
        good = 0
        for z in points
            r = try
                fv = complex_check_value(f, xk, z)
                d1 = (val(z + 1e-5) - val(z - 1e-5)) / 2e-5
                di = (val(z + 1e-5im) - val(z - 1e-5im)) / 2e-5im
                all(isfinite, (fv, d1, di)) || continue
                sc = max(1.0, abs(fv))
                abs(d1 - di) > 1e-5 * sc && continue        # (a cut of F near z)
                # (else the five-point difference with h = 10⁻³, error O(h⁴), roundoff a hundredth of the above: an
                # answer with large cancelling coefficients, (c + d x)^(5/2)/(x⁴ (a + b x)^(5/2)), was 2·10⁻⁵ off
                # with h = 10⁻⁵; a wrong answer is off by O(1) with either)
                abs(d1 - fv) <= 1e-5 * sc || abs((8 * (val(z + 1e-3) - val(z - 1e-3)) - (val(z + 2e-3) - val(z - 2e-3))) / 12e-3 - fv) <= 1e-5 * sc ||
                    complex_check_big_ok(f, F, xk, z, pv)   # (else in BigFloat: a wrong answer is off by O(1) there too)
            catch err
                (err isa InterruptException || err isa TimedOut) && rethrow()
                continue
            end
            r || return false
            good += 1
        end
        good >= 2
    end
end

# F′ = f with the parameters at each sign pattern: all positive, all negative, alternating either way (a real-mode
# answer chosen for one sign, √(-a) or atanh where a > 0 needs atan, fails at another)
# Also at points far from the real axis: real mode's identities hold near it only, log(exp(a x)) = a x while
# |Im(a x)| < π, ((1 - x)²)^(1/5) = (1 - x)^(2/5) while Re(1 - x) > 0 (a correct antiderivative passes anywhere it is
# analytic, so the points only refuse wrong ones; test "complex written powers and exponential compositions")
const SIGN_PATTERNS = ([1], [-1], [1, -1], [-1, 1])
const FAR_CHECK_POINTS = (COMPLEX_CHECK_POINTS..., 0.8 + 3.1im, 0.7 - 3.3im, 2.3 + 0.6im, 2.6 - 1.1im, -2.5 + 1.7im,
                          -2.1 - 2.6im, -0.6 - 3.4im, 3.4 + 2.2im)
function complex_answer_ok_signs(f, F, xk::String)
    np = length(complex_check_params(f, xk))
    pats = np == 0 ? SIGN_PATTERNS[1:1] : np == 1 ? SIGN_PATTERNS[1:2] : SIGN_PATTERNS
    all(s -> complex_answer_ok(f, F, xk; signs = s, points = FAR_CHECK_POINTS), pats)
end
