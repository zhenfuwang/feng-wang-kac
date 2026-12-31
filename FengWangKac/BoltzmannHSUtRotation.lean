import FengWangKac.BoltzmannHSUtWeighted

/-! # Quartic weights along the rotating collision arc -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
def loaded (f : Velocity → ℝ) (z v : Velocity) :=
  load (z+v) v * density f z v

theorem loaded_nonneg (hf : LogSlice f c C a A L) (z v : Velocity) : 0 ≤ loaded f z v :=
  mul_nonneg (load_nn _ _) (density_nonneg hf _ _)

theorem loaded_continuous (hf : LogSlice f c C a A L) :
    Continuous (Function.uncurry (loaded f)) := by
  exact (show Continuous (fun x : Velocity × Velocity => load (x.1+x.2) x.2)
    by unfold load; fun_prop).mul (density_continuous hf)

theorem weighted_transform (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hm : Expected volume (Relaxation.weight 8 f) M) :
    Expected (volume.prod volume) (fun x : Pair => ‖x.1‖^γ * loaded f x.1 x.2)
      (fee γ B I M + fee γ B I M) := by
  have hp := weighted_part hf hγ hB hi hm
  have h := hp.add (Temporal.reverse hp)
  have ht : MeasurePreserving (fun x : Pair => (x.1 + x.2, x.2))
      (volume.prod volume) (volume.prod volume) := measurePreserving_add_prod _ _
  have he : (fun x : Pair => ‖x.1‖^γ * loaded f x.1 x.2) =
      (fun x => load x.1 x.2 * part γ f x + load x.2 x.1 * part γ f x.swap) ∘ (fun x : Pair => (x.1+x.2,x.2)) := by
    funext x
    rcases x with ⟨z,v⟩
    simp only [Function.comp_apply,part,loaded,load,density,Prod.swap_prod_mk,add_sub_cancel_right,
      show v-(z+v) = -z by abel, norm_neg]
    ring
  rw [he]
  exact ⟨(ht.integrable_comp h.integrable.aestronglyMeasurable).mpr h.integrable,
    (integral_preserving ht h.integrable.aestronglyMeasurable).trans_le h.le⟩

theorem loaded_spin (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hm : Expected volume (Relaxation.weight 8 f) M) (s : ℝ) :
    Expected (spinLaw γ) (fun x => ∫ v, loaded f (spoke x s) v)
      (fee γ B I M + fee γ B I M) := by
  have h := weighted_transform hf hγ hB hi hm
  refine spinLaw_expected γ s
    (f := fun z => ∫ v, loaded f z v)
    (loaded_continuous hf).measurable.stronglyMeasurable.integral_prod_right'.measurable ?_
  rw [powerLaw_expected]
  simp_rw [← integral_const_mul]
  exact ⟨h.integrable.integral_prod_left, (integral_prod _ h.integrable).symm.trans_le h.le⟩

def rotated (f : Velocity → ℝ) (s : ℝ) (x : Spin × Velocity) :=
  loaded f (spoke x.1 s) (partner x.2 x.1 - kick s x.1)

theorem rotated_continuous (hf : LogSlice f c C a A L) :
    Continuous (Function.uncurry (rotated f)) := by
  have h : Continuous fun x : ℝ × (Spin × Velocity) => spoke x.2.1 x.1 :=
    spoke_continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
  have h₀ : Continuous fun x : ℝ × (Spin × Velocity) => spoke x.2.1 0 :=
    spoke_continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have h₁ : Continuous fun x : ℝ × (Spin × Velocity) => partner x.2.2 x.2.1 :=
    (continuous_snd.comp continuous_snd).sub h₀
  have h₂ : Continuous fun x : ℝ × (Spin × Velocity) => kick x.1 x.2.1 :=
    (h.sub h₀).const_smul ((2:ℝ)⁻¹)
  have h₃ := (loaded_continuous hf).comp (h.prodMk (h₁.sub h₂))
  exact h₃

theorem rotated_expected (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hm : Expected volume (Relaxation.weight 8 f) M) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (rotated f s) (fee γ B I M + fee γ B I M) := by
  have hmm : Measurable (fun x : Spin × Velocity => (s,x)) := measurable_prodMk_left
  have hme := (rotated_continuous hf).measurable.comp hmm
  change Measurable (rotated f s) at hme
  refine Temporal.joint (P := rotated f s) hme (fun x => loaded_nonneg hf
    (spoke x.1 s) (partner x.2 x.1 - kick s x.1)) (loaded_spin hf hγ hB hi hm s) ?_
  have hh := (weighted_transform hf hγ hB hi hm).integrable.prod_right_ae
  have hac : powerLaw γ ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [(spinLaw_preserving γ s).quasiMeasurePreserving.ae (hac.ae_le hh),spinLaw_pos γ] with x hx hx'
  have hx₀ : 0 < ‖spoke x s‖ := by rw [spoke_norm,abs_of_pos hx']; exact hx'
  have he' : Integrable (loaded f (spoke x s)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (Real.rpow_pos_of_pos hx₀ γ).ne') _).mp hx
  have he : (fun v => rotated f s (x,v)) =
      (fun v => loaded f (spoke x s) (v + (-(spoke x 0)-kick s x))) := by
    funext v
    unfold rotated partner
    dsimp
    congr 1
    abel
  change Expected volume (fun v => rotated f s (x,v)) _
  rw [he]
  exact ⟨he'.comp_add_right _,(integral_add_right_eq_self (loaded f (spoke x s)) _).le⟩

theorem rotated_formula (f : Velocity → ℝ) (s : ℝ) (x : Spin) (v : Velocity) :
    rotated f s (x,v) = load v (partner v x) * Temporal.motion f s (x,v) := by
  have he : spoke x s + (partner v x - kick s x) = v + kick s x := by
    unfold partner kick
    module
  have hw : load (v + kick s x) (partner v x - kick s x) = load v (partner v x) := by
    have hh := Regularized.kick_energy v s x
    simp only [Boltzmann.energy] at hh
    unfold load
    congr 1
    linarith
  simp only [rotated,loaded,he,hw,Temporal.motion]

theorem weighted_variation (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hm : Expected volume (Relaxation.weight 8 f) M) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (fun x => |Decay.spinChange f x.2 s x.1| *
      (1+‖x.2‖^2)^2) ((fee γ B I M + fee γ B I M) * |s|) := by
  have hj := Temporal.interval (P := Function.uncurry (rotated f)) (s := 0) (t := s)
    (rotated_continuous hf).measurable (fun x => loaded_nonneg hf _ _)
    (fun r _ => rotated_expected hf hγ hB hi hm r)
  rw [zero_sub,abs_neg] at hj
  have hc := change_continuous hf (continuous_snd (X := Spin) (Y := Velocity))
    (continuous_const (y := s)) continuous_fst
  refine hj.mono (hc.abs.measurable.mul (by fun_prop)) (fun x => by positivity) (fun x => ?_)
  rcases x with ⟨x₁,x₂⟩
  simp only [Function.uncurry,rotated_formula,integral_const_mul]
  rw [mul_comm]
  have hh := change_le hf x₂ x₁ s
  exact mul_le_mul (show (1+‖x₂‖^2)^2 ≤ load x₂ (partner x₂ x₁)
    by unfold load; exact pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg ‖partner x₂ x₁‖]) 2) hh (abs_nonneg _) (load_nn _ _)

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
