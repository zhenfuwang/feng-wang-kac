import FengWangKac.BoltzmannDecayContact
import FengWangKac.BoltzmannGrazingMass

/-! # A lower bound on the full collision term at Gaussian contact -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Spin} {R₀ D₀ M₀ L₀ K₀ A₀ C₀ : ℝ} {ρ : Measure ℝ}

theorem expectation_lower {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {P Q : Z → ℝ}
    (he : Expected μ P M) (hi : Integrable Q μ) (hC : 0 ≤ C)
    (hl : ∀ᵐ z ∂μ, -C * P z ≤ Q z) : -C * M ≤ ∫ z, Q z ∂μ := by
  refine le_trans ?_ (integral_mono_ae (he.integrable.const_mul _) hi hl)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonpos_left he.le (neg_nonpos.mpr hC)

theorem Contact.drift (h : Contact f c A v) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hf : Background f L) (hγ : VerySoft γ) (hs : FoldAngle s) :
    -(8*A*bell c A v*momentCost γ L 1)*sin s^2 ≤ angularDrift γ f v s := by
  have hb : 0 ≤ bell c A v := mul_nonneg hc (exp_pos _).le
  have he := expectation_lower (hf.moment hγ v) (hf.reflected_int hγ v s)
    (by positivity : 0 ≤ 8*A*bell c A v*sin s^2)
    (ae_of_all _ (h.reflected_lower hc ha hf hs))
  exact (le_of_eq (by ring)).trans (he.trans (hf.lower_drift hγ hs v))

def loss (b : Angular) (γ L A : ℝ) := 4*A*momentCost γ L 1*b.betaTwo

theorem loss_nonneg (b : Angular) (γ : ℝ) (hl : 0 ≤ L) (ha : 0 ≤ A) :
    0 ≤ loss b γ L A :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha)
    (momentCost_nonneg γ hl zero_le_one)) b.second_pos.le

theorem Contact.collision_lower (h : Contact f c A v) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hf : Background f L) (hs : Second (2*k) f M) (hk : 4 ≤ k)
    (hb : b.Folded) (hγ : VerySoft γ) :
    -loss b γ L A * bell c A v ≤ collision (full b γ) f f v := by
  have hl := (hf.nonneg 0).trans (hf.bound 0)
  have hm := momentCost_nonneg γ hl zero_le_one
  have hp : 0 ≤ bell c A v := mul_nonneg hc (exp_pos _).le
  obtain ⟨hi,he⟩ := hs.frame hb hγ hk v
  have hh := expectation_lower (angleMeasure_expected b) hi
    (by positivity : 0 ≤ 8*A*bell c A v*momentCost γ L 1)
    ((angleMeasure_range hb).mono fun _ h' => h.drift hc ha hf hγ h')
  rw [he,loss]
  linarith only [hh]

end Decay

end FengWangKac.Boltzmann
