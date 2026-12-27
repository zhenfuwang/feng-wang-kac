import FengWangKac.BoltzmannAverageIntegral

/-! # Upper bounds for expectations with integrability included -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

variable {P Q : α → ℝ}

structure Expected (μ : Measure α) (P : α → ℝ) (B : ℝ) : Prop where
  integrable : Integrable P μ
  le : (∫ x, P x ∂μ) ≤ B

namespace Expected

theorem const (μ : Measure α) [IsProbabilityMeasure μ] (b : ℝ) :
    Expected μ (fun _ => b) b := ⟨integrable_const _,by simp⟩

theorem add (h : Expected μ P A) (h' : Expected μ Q B) :
    Expected μ (fun x => P x + Q x) (A+B) := by
  refine ⟨h.integrable.add h'.integrable,?_⟩
  rw [integral_add h.integrable h'.integrable]
  exact add_le_add h.le h'.le

theorem scale (h : Expected μ P A) (hc : 0 ≤ c) :
    Expected μ (fun x => c * P x) (c*A) :=
  ⟨h.integrable.const_mul c,by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.le hc⟩

theorem trans (h : Expected μ P A) (he : A ≤ B) : Expected μ P B :=
  ⟨h.integrable,h.le.trans he⟩

theorem mono_ae (h : Expected μ Q A) (hm : Measurable P) (hp : ∀ᵐ x ∂μ, 0 ≤ P x)
    (he : ∀ᵐ x ∂μ, P x ≤ Q x) : Expected μ P A := by
  have hi := h.integrable.mono' hm.aestronglyMeasurable
    ((hp.and he).mono fun _ hx => (Real.norm_of_nonneg hx.1).le.trans hx.2)
  exact ⟨hi,(integral_mono_ae hi h.integrable he).trans h.le⟩

theorem mono (h : Expected μ Q A) (hm : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (he : ∀ x, P x ≤ Q x) : Expected μ P A :=
  h.mono_ae hm (ae_of_all _ hp) (ae_of_all _ he)

theorem sum {ι : Type*} {u : ι → α → ℝ} {b : ι → ℝ} (I : Finset ι)
    (h : ∀ i ∈ I, Expected μ (u i) (b i)) :
    Expected μ (fun x => ∑ i ∈ I, u i x) (∑ i ∈ I, b i) := by
  have hi (i) (hi : i ∈ I) := (h i hi).integrable
  refine ⟨integrable_finset_sum I hi,?_⟩
  rw [integral_finset_sum I hi]
  exact sum_le_sum fun i hi => (h i hi).le

theorem average {u : Mask n → α → ℝ} (h : ∀ i, Expected μ (u i) A) :
    Expected μ (fun x => avg (fun i => u i x)) A := by
  obtain ⟨hi,he⟩ := integral_avg (fun i => (h i).integrable)
  exact ⟨hi,he.le.trans (avg_le fun i => (h i).le)⟩

end Expected

end FengWangKac.Boltzmann.Sums
