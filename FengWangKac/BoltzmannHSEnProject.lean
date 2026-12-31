import FengWangKac.BoltzmannHSEnDefs

/-! # A projected mean bound with adjustable transition threshold -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

open Two (variance variance_nonneg target_le switch project)
def payment (f : Velocity → ℝ) (S : Shell) (Z : Velocity) (t δ : ℝ) (e : Direction) :=
  likelihood f S e * (variance (logGradient f (atDirection S e).1)
    (logGradient f (atDirection S e).2) Z δ + 1/(δ^2/t^6*(S.2:ℝ)^2))

theorem payment_cont (hf : LogSlice f c C a A L) (S : Shell) (Z : Velocity) (t δ : ℝ) :
    Continuous (payment f S Z t δ) := by
  have h₁ := (logGradient_cont hf).comp (at_cont S).fst
  have h₂ := (logGradient_cont hf).comp (at_cont S).snd
  exact (likelihood_cont hf _).mul
    ((((((h₁.add h₂).sub continuous_const).norm.pow 2).add
      (continuous_const.mul (h₁.norm.pow 2))).add (h₂.norm.pow 2)).add continuous_const)

theorem payment_nonneg (hf : PositiveDensity f) (S : Shell) (Z : Velocity)
    (t δ : ℝ) (e : Direction) : 0 ≤ payment f S Z t δ e :=
  mul_nonneg (product_pos hf _).le (add_nonneg (variance_nonneg _ _ _ _) (by positivity))

def factor (d : Direction) (Z : Velocity) (t δ : ℝ) (S : Shell) :=
  switch (‖cross d Z‖^2) (1/(t*δ^2*(S.2:ℝ)^2))

theorem projected (hf : PositiveDensity f) (ht' : 0 < t) (hd : 0 < δ) (S : Shell) (Z : Velocity)
    (he : e ∈ HSL.cap (d:Velocity) δ) :
    0 ≤ factor d Z t δ S * Two.flux f S (cross d Z) d δ e + 8388608 * payment f S Z t δ e ∧
    (e ∈ HSL.cap (d:Velocity) (δ/2) → rawTarget f S e ≤
      factor d Z t δ S * Two.flux f S (cross d Z) d δ e +
        8388608 * (payment f S Z t δ e + likelihood f S e * (1/(t*δ^2*(S.2:ℝ)^2)))) := by
  let v := logGradient f (atDirection S e).1
  let w := logGradient f (atDirection S e).2
  have hr : 0 < (S.2:ℝ) := S.2.property
  have hp : 0 ≤ likelihood f S e := (product_pos hf _).le
  have ht := mul_le_mul_of_nonneg_left (transverse v w Z ht' hd hr he) hp
  have hh := project (h := bump d δ e ^ 14) (x := ‖cross d Z‖^2)
    (J := Two.flux f S (cross d Z) d δ e) (m := 1/(t*δ^2*(S.2:ℝ)^2))
    (by positivity) hp (by positivity) (payment_nonneg hf S Z t δ e) (by
      unfold Two.flux curl payment difference
      dsimp [v,w] at ht
      linarith only [ht])
  refine ⟨hh.1, fun h => le_trans ?_ (hh.2 ?_)⟩
  · have hl := mul_le_mul_of_nonneg_left (target_le v w Z he) hp
    have hu := mul_nonneg hp (show 0 ≤ 1/(δ^2/t^6*(S.2:ℝ)^2) by positivity)
    change likelihood f S e * ‖cross e v‖^2 ≤
      2 * likelihood f S e * ‖cross d Z‖^2 +
        16 * (likelihood f S e * (variance v w Z δ + 1/(δ^2/t^6*(S.2:ℝ)^2)))
    linarith only [hl,hu]
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (bump_large hd h) 7
  rw [← pow_mul] at hu
  linarith only [hu]

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
