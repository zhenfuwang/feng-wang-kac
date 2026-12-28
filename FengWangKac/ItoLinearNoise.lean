import FengWangKac.ItoConditionalPhase
import FengWangKac.ItoOrthonormalField

/-! # Energy and representation of arbitrary linear combinations of the drivers -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}
variable {ι : Type*} [Fintype ι] {U : ι → ℝ × Ω → E} {W : ι → ℝ → Ω → ℝ}
  {H : Ω → ℂ}

def stepVector (W : ι → ℝ → Ω → ℝ) (s t : ℝ) (x : Ω) (i : ι) :=
  W i t x - W i s x

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit mΩ in
theorem linear_member (hp : ∀ i, (U i,W i) ∈ S) (a : ι → ℝ) :
    (fun w => ∑ i, a i • U i w, fun t x => ∑ i, a i * W i t x) ∈ S := by
  have he : (fun w => ∑ i, a i • U i w, fun t x => ∑ i, a i * W i t x) =
      ∑ i, a i • (U i,W i) := by
    apply Prod.ext
    · funext w
      simp only [Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply]
    funext t x
    simp only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact S.sum_mem fun i _ => S.smul_mem _ (hp i)

theorem OrthonormalField.square (h : OrthonormalField Q U) (a : ι → ℝ) (ht : 0 ≤ T) :
    ∀ᵐ w ∂window Q 0 T, ‖∑ i, a i • U i w‖^2 = ∑ i, (a i)^2 := by
  filter_upwards [h T ht] with w hw
  rw [← real_inner_self_eq_norm_sq,hw.inner_sum]
  simp only [starRingEnd_apply,star_trivial,sq]

end FengWangKac.Ito
