import FengWangKac.BoltzmannHardSplit
import FengWangKac.BoltzmannPovznerMean

/-! # Cancelling the high moment with a fixed multiple of the logarithmic correction -/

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

def correctionWeight (b : Angular) (c C A : ℝ) := highFactor b c C A / povznerLoss b

def growthFactor (b : Angular) (γ c C a A s K : ℝ) :=
  lowFactor b γ c C a A s +
    (highFactor b c C A + correctionWeight b c C A * povznerFactor b K + 4*b.mass) * (4/a)

theorem correction_nonneg (hb : b.Cutoff) (c C : ℝ) (hA : 0 ≤ A) :
    0 ≤ correctionWeight b c C A :=
  div_nonneg (highFactor_nonneg hb c C hA) (loss_pos b).le

theorem correction_cancel (b : Angular) (c C A : ℝ) :
    correctionWeight b c C A * povznerLoss b = highFactor b c C A :=
  div_mul_cancel₀ _ (loss_pos b).ne'

theorem povznerFactor_nonneg (hb : b.Cutoff) (hK : 0 ≤ K) : 0 ≤ povznerFactor b K :=
  mul_nonneg (by positivity) (pairFactor_pos hb).le

theorem growthFactor_pos (hb : b.Cutoff) (hs : 0 < s) (ha : 0 < a)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (γ c C : ℝ) :
    0 < growthFactor b γ c C a A s K := by
  have hl := lowFactor_pos hb hs γ c C a A
  have hg := highFactor_nonneg hb c C hA
  have hu := correction_nonneg hb c C hA
  have hm := hb.mass_pos
  have hf := povznerFactor_nonneg hb hK
  unfold growthFactor
  positivity

theorem correction_growth {J Z H P T B e p r l g m u d f q : ℝ}
    (hH : 0 ≤ H) (hP : 0 ≤ P) (he : 0 ≤ e) (hp : 0 ≤ p)
    (hr : 1 ≤ r) (hl : 0 ≤ l) (hg : 0 ≤ g) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hf : 0 ≤ f) (hq : 0 ≤ q) (hc : u*d = g)
    (hj : J ≤ l*r*(H+p) + g*(T+r*B) + 2*m*(B+q*e))
    (hz : Z ≤ -d*T + f*r*B) (hb : B ≤ q*(H+e)) :
    J + u*Z ≤ (l + (g+u*f+4*m)*q) * r * (H+u*P+p+e) := by
  let Y := H+u*P+p+e
  have h₀ : 0 ≤ u*P := mul_nonneg hu hP
  have h₁ : l*r*(H+p) ≤ l*r*Y :=
    mul_le_mul_of_nonneg_left (by dsimp [Y]; linarith) (by positivity)
  have h₂ : B ≤ q*Y :=
    hb.trans (mul_le_mul_of_nonneg_left (by dsimp [Y]; linarith) hq)
  have h₃ : q*Y ≤ r*(q*Y) := le_mul_of_one_le_left (by unfold Y; positivity) hr
  have h₄ : B+q*e ≤ 2*(r*(q*Y)) := by
    have h : q*e ≤ q*Y := mul_le_mul_of_nonneg_left (by dsimp [Y]; linarith) hq
    linarith only [h₂,h₃,h]
  have ha := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (g+u*f)*r by positivity)
  have hq' := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*m by positivity)
  have hv := mul_le_mul_of_nonneg_left hz hu
  change _ ≤ _ * r * Y
  linarith only [hj,hv,h₁,ha,hq',congrArg (· * T) hc]

end FengWangKac.Boltzmann
