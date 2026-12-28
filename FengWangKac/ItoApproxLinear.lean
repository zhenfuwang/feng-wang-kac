import FengWangKac.ItoError

/-! # Linear closure of the elementary approximation class -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

namespace Approximable

omit [BorelSpace E] [SecondCountableTopology E] in
theorem of_mem (h : Family Q ℱ S) (hp : p ∈ S) : Approximable Q S p.1 :=
  ⟨(h hp).field,fun _ _ _ hε => ⟨p,hp,(error_eq_zero EventuallyEq.rfl).trans_le hε.le⟩⟩

theorem add (hu : Approximable Q S u) (hv : Approximable Q S v) (h : Family Q ℱ S) :
    Approximable Q S (u + v) := by
  refine ⟨hu.finite.add hv.finite,?_⟩
  intro T ht ε hε
  obtain ⟨p,hp,h₁⟩ := hu.approx T ht (ε/4) (by positivity)
  obtain ⟨q,hq,h₂⟩ := hv.approx T ht (ε/4) (by positivity)
  refine ⟨p+q,S.add_mem hp hq,?_⟩
  have he := error_triangle ((h hp).field.add (h hq).field) (hu.finite.add hv.finite)
    (hu.finite.add (h hq).field) ht
  rw [error_add,add_comm u v,add_comm u q.1,error_add] at he
  have hx : error Q T v q.1 = error Q T q.1 v := by
    unfold error
    exact integral_congr_ae (ae_of_all _ fun w => by dsimp only; rw [norm_sub_rev])
  rw [hx,add_comm v u] at he
  refine he.trans ?_
  change error Q T p.1 u ≤ _ at h₁
  change error Q T q.1 v ≤ _ at h₂
  linarith only [h₁,h₂]

theorem smul (hu : Approximable Q S u) (c : ℝ) : Approximable Q S (c • u) := by
  refine ⟨hu.finite.smul c,?_⟩
  intro T ht ε hε
  obtain ⟨p,hp,hb⟩ := hu.approx T ht (ε/(‖c‖^2 + 1)) (by positivity)
  refine ⟨c • p,S.smul_mem c hp,?_⟩
  change error Q T (c • p.1) (c • u) ≤ _
  rw [error_smul]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem sub (hu : Approximable Q S u) (hv : Approximable Q S v) (h : Family Q ℱ S) :
    Approximable Q S (u - v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.smul (-1)) h

end Approximable

end FengWangKac.Ito
