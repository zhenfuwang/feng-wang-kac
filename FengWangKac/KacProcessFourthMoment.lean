import FengWangKac.KacProcessFourthDerivative

/-! # A fourth-moment modulus on the entire time half-line -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

theorem scale_fourth {u : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < δ) (hu : u ≤ δ^4) :
    C * (δ⁻¹)^3 * (u*B) + δ*B ≤ (C+1)*B*δ := by
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hB)
    (by positivity : 0 ≤ C * (δ⁻¹)^3)
  refine (add_le_add_right he _).trans_eq ?_
  field_simp

/-- At mesh size δ⁴ the mean fourth power of an increment is at most
a constant times the length of the increment times δ. -/
def FourthModulus (Q : Measure Ω) (Y : ℝ → Ω → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ {s t δ : ℝ}, 0 ≤ s → s ≤ t → 0 < δ → δ ≤ 1 → t-s ≤ δ^4 →
    Integrable (fun x => (Y t x - Y s x)^4) Q ∧
    (∫ x, (Y t x - Y s x)^4 ∂Q) ≤ (t-s)*(A*δ)

theorem Realization.fourth_moment (h : Realization (propagator W hn) μ Q X)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    FourthModulus Q (fun t x => φ (X t x)) := by
  obtain ⟨C,g,ha⟩ := moment_control W hn hc hk
  have hp := ha.nonneg
  have hb := budget_nonneg W g
  refine ⟨(C+1)*budget W g,by positivity,?_⟩
  intro s t δ hs hst hd he hu
  have h4 := h.fourth_balance hs hst hc hk
  refine ⟨h4.final,h4.estimate hst ?_⟩
  intro r hr
  exact (h.fourth_derivative hs hr.1 hc hk ha hd he).trans
    (scale_fourth hp hb hd ((sub_le_sub_right hr.2 s).trans hu))

end FengWangKac.KacProcess
