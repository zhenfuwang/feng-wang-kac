import FengWangKac.LandauStageUpper

/-! # Testing a finite-time solution and passing through the initial trace -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Flow
open WeakTimeMass MomentGrowth

theorem compact_test (h : Flow S u σ)
    {φ : Velocity → ℝ} (hts : t ≤ S)
    (ht : 0 < t) (hw : FluxWeight (u t) B α) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    HasDerivAt (fun s => ∫ v, φ v * u s v) (∫ v, u t v * action (u t) φ (σ t) v) t := by
  have hs := h.smooth
  let D (s : ℝ) (v : Velocity) := deriv (fun r => u r v) s
  have htD (s : ℝ) (hs' : 0 < s) (v : Velocity) :
      HasDerivAt (fun r => u r v) (D s v) s := by
    exact (h.time s hs' v).hasDerivAt
  have hcD : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ univ) := by
    have hd : ContinuousOn (fun z => fderiv ℝ (Function.uncurry u) z ((1 : ℝ),(0 : Velocity)))
        (Ioi 0 ×ˢ univ) :=
      (hs.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (by simp)).clm_apply
        continuousOn_const
    apply hd.congr
    rintro ⟨s,v⟩ hs'
    have hline : HasDerivAt (fun u => (u,v)) (1,0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s v)
    have hg : DifferentiableAt ℝ (Function.uncurry u) (s,v) :=
      (hs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hs')).differentiableAt (by simp)
    have hder := hg.hasFDerivAt.comp_hasDerivAt s hline
    exact (htD s hs'.1 v).unique hder
  have he := (compact_derivative (fun s h' => (h.space s h').continuous)
    hcD htD hφ.continuous hk ht).2
  unfold D at he
  simp_rw [h.equation t ht hts] at he
  rw [hw.weak_mass (spatial hs t ht) hφ hk (σ t) (h.factor t ht)] at he
  exact he

theorem continuous_mass (h : Flow S u σ)
    (hα : 0 < α) (hg : ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    ContinuousOn (Function.uncurry (truncatedMass u)) (Ici 0 ×ˢ univ) := by
  refine continuousOn_of_dominated
    (F := fun x : ℝ × ℝ => fun v => massCutoff x.2 v * u x.1 v)
    (fun x hx => ((MomentGrowth.cutoff_smooth x.2).continuous.mul
      (h.slice _ hx.1)).aestronglyMeasurable)
    ?_ ((gaussian_integrable_velocity hα).const_mul A) ?_
  · intro x hx
    filter_upwards with v
    have hp : 0 ≤ massCutoff x.2 v := fluxCutoff_nonneg _ _
    have hn := h.nonneg _ hx.1 v
    rw [Real.norm_of_nonneg (mul_nonneg hp hn)]
    exact (mul_le_of_le_one_left hn (fluxCutoff_le_one _ _)).trans (hg _ hx.1 v)
  · filter_upwards with v
    have hx : Continuous (fun x : ℝ × ℝ => massCutoff x.2 v) :=
      (fluxCutoff_smooth 2).continuous.comp (continuous_snd.smul continuous_const)
    exact hx.continuousOn.mul (h.continuous.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx.1,mem_univ _⟩))

end Flow

end Stage

end Landau

end FengWangKac
