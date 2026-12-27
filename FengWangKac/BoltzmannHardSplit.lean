import FengWangKac.BoltzmannEntropyLinear
import FengWangKac.BoltzmannHighMarginal

/-! # Splitting the entropy derivative at pair energy twice the squared threshold -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}

theorem Combination.log_pairs {U V : Rate} (h : Combination W U V 1 1)
    (h₁ : FiniteProduction U F f k) (h₂ : FiniteProduction V F f k) :
    pairs (logPair W F (tensorDensity f)) =
      pairs (logPair U F (tensorDensity f)) + pairs (logPair V F (tensorDensity f)) := by
  have hh (i j : Fin n) (hi : i < j) : logPair W F (tensorDensity f) i j =
      1 * logPair U F (tensorDensity f) i j + 1 * logPair V F (tensorDensity f) i j := by
    rw [logPair_eq _ _ _ hi.ne,logPair_eq _ _ _ hi.ne,logPair_eq _ _ _ hi.ne]
    exact h.particle_integral hi.ne ((W.particle hi.ne).logFlux F (tensorDensity f))
      (h₁.pair i j hi.ne).logarithm (h₂.pair i j hi.ne).logarithm
  simpa only [one_mul] using linear_pairs hh

def lowFactor (b : Angular) (γ c C a A s : ℝ) :=
  productionConstant c C a A s * (2^γ * b.mass)

theorem lowFactor_pos (hb : b.Cutoff) (hs : 0 < s) (γ c C a A : ℝ) :
    0 < lowFactor b γ c C a A s :=
  mul_pos (productionConstant_pos _ _ _ _ hs) (mul_pos (by positivity) hb.mass_pos)

def hardEntropyRate (b : Angular) (γ D : ℝ) (F : Configuration n → ℝ)
    (f : Velocity → ℝ) (k : Fin n) :=
  entropyRate ((full b γ).below D) F f (fun v => Q (full b γ) f f v / f v) k

theorem SectorLaw.hard_split_rate (hx : SectorLaw S x) (hS : Sector S M) (hn : 2 ≤ n)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A) (hm : Measurable f)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R) (hd : 2*R^2 ≤ D)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) (k : Fin n) :
    hardEntropyRate b γ D x f k ≤
      lowFactor b γ c C a A s * R^γ *
        (normalizedEntropy x (tensorDensity f) + (n:ℝ) ^ (-kappa s)) +
      highFactor b c C A * (expectation x (Tmoment γ R) + R^γ * expectation x (Bmoment R)) +
      2*b.mass * (expectation x (Bmoment R) + (4/a) * windowError C a R) := by
  have h₀ := hx.finite hS (hard_bounded hb hγ D) hf h k
  have hl := hard_bounded hb hγ (2*R^2)
  have h₁ := hx.finite hS hl hf h k
  have h₂ := hx.finite hS (high_bounded hb hγ D R) hf h k
  have hh := bounded_production hx.symmetric (hx.entropy hS hf h) hf h hn hl hs hs' ha h₁
  rw [hardBound_radius b γ (by linarith : 0 ≤ R),← mul_assoc,← lowFactor] at hh
  have ht := hx.high_particle hS hn hf h hb hγ hγ' hR h₂
  have hw := hx.high_marginal hS hf h hm hb hγ hγ' hR k
  rw [hardEntropyRate,← funext (projection_eq hf (full b γ)),
    entropyRate_eq h₀ (hx.hard_first hS hf h hm hb hγ hγ' k),
    (hard_split b γ hd).log_pairs h₁ h₂,mul_add]
  rw [production] at hh
  linarith only [hh,ht,hw]

end FengWangKac.Boltzmann
