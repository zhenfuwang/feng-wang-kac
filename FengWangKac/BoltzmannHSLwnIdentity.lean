import FengWangKac.BoltzmannHSLwnAction

/-! # A global weak identity without compactness in unused particle labels -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ℝ → Configuration n → ℝ}

theorem weighted_test_limit (hf : Integrable F) (hg : Continuous G) (hM : ∀ V, ‖G V‖ ≤ M) :
    Tendsto (fun m => ∫ V, (mask (n := n) m * G) V * F V) atTop (𝓝 (∫ V, G V * F V)) := by
  simp only [Pi.mul_apply,mul_assoc]
  exact weighted_limit (hf.bdd_mul hg.aestronglyMeasurable ⟨M,hM⟩)

theorem full_identity (hw : WeakMaster b γ f₀ C₀ a Z)
    (hz : ∀ t, 0 ≤ t → FisherLaw (Z t) I) (hb : First b) (hγ : VerySoft γ)
    (ht : 0 ≤ t) (hr : ContDiff ℝ 2 G) (hl : Lip G L) (hM : ∀ V, ‖G V‖ ≤ M) :
    IntervalIntegrable (fun s => action b γ (Z s) G) volume 0 t ∧
      (∫ V, G V * Z t V) - (∫ V, G V * Z 0 V) =
        ∫ s in (0:ℝ)..t, action b γ (Z s) G := by
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let X m s := Boltzmann.action b γ (mask (n := n) m * G) (Z s)
  have hu (m) := hw.weak _ (mask_smooth m hr) (mask_compact m G) t ht
  have hm (m) : AEStronglyMeasurable (X m) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hu m).1).aestronglyMeasurable
  have hi : Integrable (fun _ => loose n b L I) μ :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hd (m) : ∀ᵐ s ∂μ, ‖X m s‖ ≤ loose n b L I := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s hs
    exact (hz s hs.1.le).action_bound hb hγ hl m
  have he : ∀ᵐ s ∂μ, Tendsto (fun m => X m s) atTop (𝓝 (action b γ (Z s) G)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s hs
    exact (hz s hs.1.le).action_limit hb hγ hl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm he) ?_,?_⟩
  · filter_upwards [he,ae_all_iff.mpr hd] with s hs hs'
    exact le_of_tendsto' hs.norm hs'
  apply tendsto_nhds_unique_of_eventuallyEq
    ((weighted_test_limit (hz t ht).integrable hl.cont hM).sub
      (weighted_test_limit (hz 0 le_rfl).integrable hl.cont hM))
    (tendsto_integral_of_dominated_convergence _ hm hi hd he)
  filter_upwards with m
  have h₀ : (∫ V, (mask (n := n) m * G) V * Z 0 V) =
      ∫ V, (mask (n := n) m * G) V * tensorDensity f₀ V := by
    apply integral_congr_ae
    filter_upwards [hw.initial] with V hV
    rw [hV]
  rw [(hu m).2,h₀,add_sub_cancel_left,intervalIntegral.integral_of_le ht]

theorem increment (hw : WeakMaster b γ f₀ C₀ a Z)
    (hz : ∀ t, 0 ≤ t → FisherLaw (Z t) I) (hb : First b) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : ContDiff ℝ 2 G) (hl : Lip G L) (hM : ∀ V, ‖G V‖ ≤ M) :
    IntervalIntegrable (fun r => action b γ (Z r) G) volume s t ∧
      (∫ V, G V * Z t V) - (∫ V, G V * Z s V) =
        ∫ r in s..t, action b γ (Z r) G := by
  obtain ⟨hi,he⟩ := full_identity hw hz hb hγ ht hr hl hM
  obtain ⟨hi',he'⟩ := full_identity hw hz hb hγ hs hr hl hM
  refine ⟨hi'.symm.trans hi,?_⟩
  rw [← intervalIntegral.integral_interval_sub_left hi hi',← he,← he']
  ring

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
