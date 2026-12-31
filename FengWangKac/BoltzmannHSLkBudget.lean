import FengWangKac.BoltzmannHSLkTest

/-! # A signed expectation retaining the radial dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


def budget (n : ℕ) (s α η K : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  2 * η * bill n s α f p +
  residual n K η / (1 + s) ^ 2 * product f (Relaxation.weight 2 f) p +
  (-1 / 100) * product (stored n s f) f p

theorem budget_eq (n : ℕ) (s α η K : ℝ) (f : Velocity → ℝ) (p : Pair) :
    budget n s α η K f p = product f f p *
      paid n s α η K (bracket p.1) (bracket p.2) (speed p) := by
  simp only [budget, bill, stored, paid, partnerCost, Relaxation.weight, product, Prod.mk.eta]
  ring

theorem budget_meas (hf : Measurable f) (n : ℕ) (s α η K : ℝ) :
    Measurable (budget n s α η K f) := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hm := stored_meas hf n s
  have hi := bill_meas hf n s α
  unfold budget product Relaxation.weight
  fun_prop

theorem budget_mean (hf : LogSlice f c C a A L) (hs : 0 ≤ s) (hα : VerySoft α)
    (hB : Expected volume (fun w => f w ^ 3) B) (hM : moment 2 f ≤ M)
    (hη : 0 < η) (hK : 0 < K) (hsmall : 2 * η * (M + radialCost α B) ≤ 1 / 200)
    (n : ℕ) :
    Expected volume (budget n s α η K f)
      (residual n K η / (1 + s) ^ 2 * M - dissipation n s f / 200) := by
  have hd := dissipation_nonneg hf.density hs n
  have hb := (bill_mean hf hs hα hB n).scale (show 0 ≤ 2 * η by positivity)
  have hp : Expected volume (product f (Relaxation.weight 2 f)) M := by
    refine ⟨hf.density.integrable.mul_prod (weight_int hf (by decide : 0 < 2)), ?_⟩
    change (∫ p : Pair, f p.1 * Relaxation.weight 2 f p.2 ∂(volume.prod volume)) ≤ _
    rw [integral_prod_mul, hf.density.mass, one_mul]
    exact hM
  have hq : Expected volume (fun p => (-1 / 100) * product (stored n s f) f p)
      ((-1 / 100) * dissipation n s f) := by
    refine ⟨((stored_int hf hs n).mul_prod hf.density.integrable).const_mul _, ?_⟩
    rw [integral_const_mul]
    change (-1 / 100) * (∫ p : Pair, stored n s f p.1 * f p.2 ∂(volume.prod volume)) ≤ _
    rw [integral_prod_mul, hf.density.mass, mul_one]
    exact le_rfl
  have h := (hb.add (hp.scale
    (div_nonneg (residual_pos hK hη n).le (sq_nonneg (1 + s))))).add hq
  refine h.trans ?_
  have he := (mul_le_mul_of_nonneg_left (add_le_add_left hM (radialCost α B))
    (mul_pos zero_lt_two hη).le)
  linarith only [mul_le_mul_of_nonneg_right he hd, mul_le_mul_of_nonneg_right hsmall hd]

def majorant (n : ℕ) (s α η K : ℝ) (f : Velocity → ℝ) (b : Angular) (x : Event) :=
  both (budget n s α η K f) x.1 * secondWeight b (cosine x.1 x.2)

theorem majorant_mean (hf : LogSlice f c C a A L) (hs : 0 ≤ s) (hα : VerySoft α)
    (hB : Expected volume (fun w => f w ^ 3) B) (hM : moment 2 f ≤ M)
    (hη : 0 < η) (hK : 0 < K) (hsmall : 2 * η * (M + radialCost α B) ≤ 1 / 200)
    (n : ℕ) (b : Angular) :
    Expected events (majorant n s α η K f b)
      (2 * (residual n K η / (1 + s) ^ 2 * M - dissipation n s f / 200) * b.betaTwo) := by
  have hm := budget_meas hf.continuous.measurable n s α η K
  have he := budget_mean hf hs hα hB hM hη hK hsmall n
  obtain ⟨hi,hj⟩ := both_integral he.integrable
  exact angular_expectation (hm.add (hm.comp measurable_swap))
    ⟨hi,hj.trans_le (mul_le_mul_of_nonneg_left he.le zero_le_two)⟩ b

end Continuation.Uniform
end FengWangKac.Boltzmann
