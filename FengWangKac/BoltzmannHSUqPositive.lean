import FengWangKac.BoltzmannHSUqCollision
import FengWangKac.BoltzmannHSEpScheme

/-! # Everywhere positive representatives without changing any time slice in L¹ -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
/-- A countable lower envelope is used only to assign positive values on
the negligible set where pointwise convergence is unavailable. -/
def version (S : Scheme b γ f) (φ : ℕ → ℕ) (t : ℝ) (v : Velocity) :=
  max (S.representative φ t v) (⨅ n : ℕ, freeze (S.path n) n t v)

theorem version_measurable (S : Scheme b γ f) (φ : ℕ → ℕ) :
    Measurable (Function.uncurry (version S φ)) := by
  have hm (n : ℕ) : Measurable (Function.uncurry (freeze (S.path n) n)) := by
    obtain ⟨_,_,_,_,_,h⟩ := S.regular n n (Nat.cast_nonneg n)
    exact h.curve.measurable
  exact (S.measurable_rep φ).max (Measurable.iInf hm)

theorem version_canonical (S : Scheme b γ f) (φ : ℕ → ℕ) (ht : 0 ≤ t)
    (he : Tendsto (fun n => S.path (φ n) t v) atTop (𝓝 r)) (hφ : StrictMono φ) :
    version S φ t v = r := by
  rw [version,canonical S φ ht he]
  refine max_eq_left (ge_of_tendsto he ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
    (eventually_ge_atTop t)] with n hn
  have hh : BddBelow (range (fun i : ℕ => freeze (S.path i) i t v)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ((S.positive i (le_min (Nat.cast_nonneg i) (le_max_right _ _))).pos v).le
  have hl := ciInf_le hh (φ n)
  change t ≤ (φ n:ℝ) at hn
  rwa [freeze_eq _ ⟨ht,hn⟩] at hl

theorem version_eq (h : S.Limit φ u) (ht : 0 ≤ t) :
    version S φ t =ᵐ[volume] u t :=
  (h.pointwise t ht).mono fun _ hv => version_canonical S φ ht hv h.strict

theorem version_floor (S : Scheme b γ f) (φ : ℕ → ℕ) (hT : 0 ≤ T) :
    ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∀ t ∈ Icc 0 T, ∀ v, bell c A v ≤ version S φ t v := by
  obtain ⟨c,hc,A,hA,hl⟩ := scheme_floor S hT
  refine ⟨c,hc,A,hA,fun t ht v => (le_ciInf ?_).trans (le_max_right _ _)⟩
  intro n
  exact hl n _ ⟨le_min (Nat.cast_nonneg n) (le_max_right _ _),
    (min_le_right _ _).trans (max_le ht.2 hT)⟩ v

theorem version_positive (S : Scheme b γ f) (φ : ℕ → ℕ) (ht : 0 ≤ t) (v : Velocity) :
    0 < version S φ t v := by
  obtain ⟨c,hc,A,_,hl⟩ := version_floor S φ ht
  exact (mul_pos hc (exp_pos _)).trans_le (hl _ (right_mem_Icc.mpr ht) v)

theorem version_limit (h : S.Limit φ u) : S.Limit φ (version S φ) := by
  refine ⟨h.strict,?_,version_measurable S φ,?_,?_,?_⟩
  · funext v
    refine version_canonical S φ le_rfl ?_ h.strict
    simp only [S.initial]
    exact tendsto_const_nhds
  · intro t ht
    have he := version_eq h ht
    have hm : Measurable (fun v : Velocity => (t,v)) := measurable_const.prodMk measurable_id
    have hm' : Measurable (version S φ t) := by
      simpa only [Function.comp_def,Function.uncurry] using (version_measurable S φ).comp hm
    exact ⟨hm',
      fun v => (version_positive S φ ht v).le,(h.density _ ht).integrable.congr he.symm,
      (integral_congr_ae he).trans (h.density _ ht).mass⟩
  · intro t ht
    filter_upwards [h.pointwise t ht,version_eq h ht] with v hv he
    rwa [he]
  intro t ht
  refine (h.strong t ht).congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
  filter_upwards [version_eq h ht] with v hv
  rw [hv]

theorem version_density (h : S.Limit φ u) (ht : 0 ≤ t) :
    PositiveDensity (version S φ t) :=
  ⟨version_positive _ _ ht,((version_limit h).density t ht).mass⟩

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
