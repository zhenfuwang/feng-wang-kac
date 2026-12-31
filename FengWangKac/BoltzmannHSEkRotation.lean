import FengWangKac.BoltzmannHSEkCost

/-! # The integrated angular derivative bound is invariant along a rotating collision -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

/-- Here the first argument is relative velocity and the second is the partner. -/
def density (f : Velocity → ℝ) (z v : Velocity) :=
  ‖z‖ * (slope f (z+v) * f v + slope f v * f (z+v))

theorem density_nonneg (hf : LogSlice f c C a A L) (z v : Velocity) : 0 ≤ density f z v :=
  mul_nonneg (norm_nonneg _) (add_nonneg
    (mul_nonneg (slope_nonneg _ _) (hf.density.pos _).le)
    (mul_nonneg (slope_nonneg _ _) (hf.density.pos _).le))

theorem density_continuous (hf : LogSlice f c C a A L) :
    Continuous (Function.uncurry (density f)) := by
  have := slope_continuous hf
  have := hf.continuous
  unfold Function.uncurry density
  fun_prop

theorem transformed (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) :
    Expected (volume.prod volume) (fun x : Pair => ‖x.1‖^γ * density f x.1 x.2)
      (cost γ B I + cost γ B I) := by
  have hp := part_expected hf hγ hB hi
  have h := hp.add (reverse hp)
  have ht : MeasurePreserving (fun x : Pair => (x.1 + x.2, x.2))
      (volume.prod volume) (volume.prod volume) := measurePreserving_add_prod _ _
  have he : (fun x : Pair => ‖x.1‖^γ * density f x.1 x.2) =
      (fun x => part γ f x + part γ f x.swap) ∘ (fun x : Pair => (x.1+x.2,x.2)) := by
    funext x
    rcases x with ⟨z,v⟩
    simp only [Function.comp_apply,part,density,Prod.swap_prod_mk,add_sub_cancel_right,
      show v-(z+v) = -z by abel, norm_neg]
    ring
  rw [he]
  exact ⟨(ht.integrable_comp h.integrable.aestronglyMeasurable).mpr h.integrable,
    (integral_preserving ht h.integrable.aestronglyMeasurable).trans_le h.le⟩

theorem density_spin (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) (s : ℝ) :
    Expected (spinLaw γ) (fun x => ∫ v, density f (spoke x s) v)
      (cost γ B I + cost γ B I) := by
  have h := transformed hf hγ hB hi
  refine spinLaw_expected γ s
    (f := fun z => ∫ v, density f z v)
    (density_continuous hf).measurable.stronglyMeasurable.integral_prod_right'.measurable ?_
  rw [powerLaw_expected]
  simp_rw [← integral_const_mul]
  exact ⟨h.integrable.integral_prod_left, (integral_prod _ h.integrable).symm.trans_le h.le⟩

def motion (f : Velocity → ℝ) (s : ℝ) (x : Spin × Velocity) :=
  density f (spoke x.1 s) (partner x.2 x.1 - kick s x.1)

theorem motion_continuous (hf : LogSlice f c C a A L) :
    Continuous (Function.uncurry (motion f)) := by
  have h : Continuous fun x : ℝ × (Spin × Velocity) => spoke x.2.1 x.1 :=
    spoke_continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
  have h₀ : Continuous fun x : ℝ × (Spin × Velocity) => spoke x.2.1 0 :=
    spoke_continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have h₁ : Continuous fun x : ℝ × (Spin × Velocity) => partner x.2.2 x.2.1 :=
    (continuous_snd.comp continuous_snd).sub h₀
  have h₂ : Continuous fun x : ℝ × (Spin × Velocity) => kick x.1 x.2.1 :=
    (h.sub h₀).const_smul ((2:ℝ)⁻¹)
  have h₃ := (density_continuous hf).comp (h.prodMk (h₁.sub h₂))
  exact h₃

theorem motion_expected (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (motion f s) (cost γ B I + cost γ B I) := by
  have hmm : Measurable (fun x : Spin × Velocity => (s,x)) := measurable_prodMk_left
  have hm := (motion_continuous hf).measurable.comp hmm
  change Measurable (motion f s) at hm
  refine joint (P := motion f s) hm (fun x => density_nonneg hf
    (spoke x.1 s) (partner x.2 x.1 - kick s x.1)) (density_spin hf hγ hB hi s) ?_
  have hh := (transformed hf hγ hB hi).integrable.prod_right_ae
  have hac : powerLaw γ ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [(spinLaw_preserving γ s).quasiMeasurePreserving.ae (hac.ae_le hh),spinLaw_pos γ] with x hx hx'
  have hx₀ : 0 < ‖spoke x s‖ := by rw [spoke_norm,abs_of_pos hx']; exact hx'
  have he' : Integrable (density f (spoke x s)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (Real.rpow_pos_of_pos hx₀ γ).ne') _).mp hx
  have he : (fun v => motion f s (x,v)) =
      (fun v => density f (spoke x s) (v + (-(spoke x 0)-kick s x))) := by
    funext v
    unfold motion partner
    dsimp
    congr 1
    abel
  change Expected volume (fun v => motion f s (x,v)) _
  rw [he]
  exact ⟨he'.comp_add_right _,(integral_add_right_eq_self (density f (spoke x s)) _).le⟩

end Fisher.Temporal
end FengWangKac.Boltzmann
