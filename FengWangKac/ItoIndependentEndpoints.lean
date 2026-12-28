import FengWangKac.ItoProductSecond

/-! # Opposite-endpoint identity for two independent processes -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {R : Measure Ξ}
  {𝒢 : Filtration ℝ mΞ} {U : ℝ → Ξ → ℂ} {d : ℝ × Ξ → ℂ}
  {K : Ω × Ξ → ℂ}

variable [IsFiniteMeasure Q] [IsFiniteMeasure R]

theorem Balance.independent_endpoints (h : Balance Q ℱ Z u) (g : Balance R 𝒢 U d)
    (hs : 0 ≤ s) (hk : Weight (joint ℱ 𝒢) s K) (t : ℝ) :
    Endpoints (Q.prod R) s t (fun r => ∫ p, K p * (Z r p.1 * U r p.2) ∂Q.prod R)
      (fun r p => Z r p.1) (fun r p => U r p.2)
      (fun w => K w.2 * d (w.1,w.2.2)) (fun w => K w.2 * u (w.1,w.2.1)) := by
  intro a b hsa hab _
  have ha := hs.trans hsa
  have hb := ha.trans hab
  have hz := h.observable.weight ha
  have hu := g.observable.weight hb
  have h₀ := hk.later hsa
  have h₁ := h₀.later hab
  have e := g.second Q ha hab (h₁.mul ((hz.fst 𝒢).later hab))
    (fun x => (h₀.section_right x).mul (Weight.const 𝒢 a (Z a x)))
  have f := h.first R ha hab (h₁.mul (hu.snd ℱ))
    (fun y => (h₀.section_left y).mul (Weight.const ℱ a (U b y)))
  have i := ((hz.fst 𝒢).local_mul (hk.local_mul (g.rate.snd Q))).interval ha hab
  have j := ((hu.snd ℱ).local_mul (hk.local_mul (h.rate.fst R))).interval ha hab
  rw [integral_add i j]
  simp only [mul_assoc] at e f
  simp only [mul_comm (U b _) (Z _ _)] at f
  simp only [mul_left_comm (Z a _) (K _),mul_left_comm (U b _) (K _)]
  rw [← e,← f]
  ring

end FengWangKac.Ito
