import FengWangKac.BoltzmannExamplesQuadratic

/-! # Finite convex mixtures of densities with logarithmic derivative bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Examples
open Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}

variable {I : Finset ι} {F : ι → Velocity → ℝ} {p : ι → ℝ}

theorem Admissible.mix (hf : Admissible f) (hg : Admissible g) (he : δ ∈ Icc (0:ℝ) 1) :
    Admissible (Appendix.mix δ f g) := by
  obtain ⟨_,_,_,hf⟩ := hf
  obtain ⟨_,_,_,hg⟩ := hg
  exact ⟨_,_,_,hf.mix hg he⟩

theorem mixture (hf : ∀ i ∈ I, Admissible (F i)) (hp : ∀ i ∈ I, 0 ≤ p i)
    (hs : ∑ i ∈ I, p i = 1) :
    Admissible (fun v => ∑ i ∈ I, p i * F i v) := by
  classical
  induction I using Finset.induction_on generalizing p with
  | empty => simp at hs
  | @insert i I hi ih =>
    have h := hf i (Finset.mem_insert_self _ _)
    have h₁ := hp i (Finset.mem_insert_self _ _)
    have h₂ (j) (hj : j ∈ I) := hp j (Finset.mem_insert_of_mem hj)
    have ht := Finset.sum_nonneg h₂
    rw [Finset.sum_insert hi] at hs
    simp only [Finset.sum_insert hi]
    rcases ht.eq_or_lt with hz|hz
    · have he := (Finset.sum_eq_zero_iff_of_nonneg h₂).mp hz.symm
      have hh (v : Velocity) : ∑ j ∈ I, p j * F j v = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [he j hj,zero_mul]
      have hp' : p i = 1 := by linarith only [hs,hz]
      simpa only [hh,hp',one_mul,add_zero] using h
    let r := ∑ i ∈ I, p i
    have hr : 0 < r := hz
    have he : p i + r = 1 := hs
    have hg := ih (p := fun j => p j / r)
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => div_nonneg (h₂ j hj) hr.le)
      (by rw [← Finset.sum_div]; exact div_self hr.ne')
    have hm := h.mix hg (δ := r) ⟨hr.le,by linarith only [he,h₁]⟩
    convert hm using 1
    funext v
    rw [Appendix.mix,show 1-r=p i by linarith only [he],Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']

theorem gaussian_mixture {P : ι → Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
    (hP : ∀ i ∈ I, ∀ v, v ≠ 0 → 0 < P i v v) (w : ι → Velocity)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hs : ∑ i ∈ I, p i = 1) :
    Admissible (fun v => ∑ i ∈ I, p i * gaussian (P i) (w i) v) :=
  mixture (F := fun i => gaussian (P i) (w i)) (fun i hi => gaussian_data (hP i hi) _) hp hs

end Examples

end FengWangKac.Boltzmann
