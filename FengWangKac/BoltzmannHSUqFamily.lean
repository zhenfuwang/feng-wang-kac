import FengWangKac.BoltzmannHSUqInterpolation

/-! # Uniform control and convergence in all space seminorms -/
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
/-- Uniform estimates in the index and in time. -/
def RegularFamily (I : Set ℝ) (flows : ℕ → ℝ → Velocity → ℝ) : Prop :=
  ∀ k d, ∃ M ≥ 0, ∀ n, ∀ t ∈ I, Shape k d M (flows n t)

/-- Simultaneous convergence in every weighted mixed difference. -/
def Strongly (I : Set ℝ) (flows : ℕ → ℝ → Velocity → ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ k d, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ I, Shape k d ε (flows n t - u t)

theorem branch_limit (he : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (g v)))
    (xs : List Velocity) (v : Velocity) :
    Tendsto (fun n => branch xs (seq n) v) atTop (𝓝 (branch xs g v)) := by
  induction xs generalizing v with
  | nil => exact he v
  | cons x xs ih => exact (ih (v+x)).sub (ih v)

theorem RegularFamily.bound (h : RegularFamily I flows)
    (he : ∀ t ∈ I, ∀ v, Tendsto (fun n => flows n t v) atTop (𝓝 (u t v))) :
    ∀ k d, ∃ M ≥ 0, (∀ n, ∀ t ∈ I, Shape k d M (flows n t)) ∧
      ∀ t ∈ I, Shape k d M (u t) := by
  intro k d
  obtain ⟨M,hM,hm⟩ := h k d
  refine ⟨M,hM,hm,fun t ht xs hw hn v => ?_⟩
  exact le_of_tendsto' (branch_limit (seq := fun n => flows n t) (he t ht) xs v).abs
    (fun n => hm n t ht hw hn v)

theorem RegularFamily.uniform (h : RegularFamily I flows)
    (he : ∀ t ∈ I, ∀ v, Tendsto (fun n => flows n t v) atTop (𝓝 (u t v))) :
    Uniform I u := fun k d => by
  obtain ⟨M,hM,_,hm⟩ := h.bound he k d
  exact ⟨M,hM,hm⟩

theorem RegularFamily.pointwise (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Ici 0) (hu : S.Limit φ u)
    (t : ℝ) (ht : t ∈ I) (v : Velocity) :
    Tendsto (fun n => S.path (φ n) t v) atTop (𝓝 (S.representative φ t v)) := by
  obtain ⟨_,_,hm⟩ := h 0 1
  exact canonical_pointwise hu (hi ht) (fun n => hm n t ht) v

theorem RegularFamily.strongly (h : RegularFamily I flows) (hu : Uniform I u)
    (he : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ I, ∀ v, |flows n t v - u t v| ≤ ε) :
    Strongly I flows u := by
  intro k d ε hε
  obtain ⟨M,hM,hm⟩ := h (2*k) (d+1)
  obtain ⟨K,hK,hk⟩ := hu (2*k) (d+1)
  obtain ⟨δ,hδ,hd⟩ := weighted_control (add_nonneg hM hK) hε k d
  filter_upwards [he δ hδ] with n hn t ht
  exact hd (hn t ht) (shape_sub (hm n t ht) (hk t ht))

theorem RegularFamily.convergence (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Icc 0 T)
    (hu : S.Limit φ u) : Strongly I (S.path ∘ φ) (S.representative φ) := by
  have he := h.pointwise (fun _ ht => (hi ht).1) hu
  obtain ⟨M,hM,hm,hz⟩ := h.bound he 4 2
  refine h.strongly (h.uniform he) ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := uniform_of_distance (add_nonneg hM hM) hε
  filter_upwards [uniform_distance (canonical_limit hu) hδ T] with n hn t ht
  exact hd (shape_sub (hm n t ht) (hz t ht)) (hn t (hi ht))

theorem Strongly.jets (h : Strongly I flows u) (k d : ℕ)
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t ∈ I, Jet k d (flows n t - u t) ε := by
  filter_upwards [h k (d+1) ε hε] with n hn t ht
  exact (hn t ht).jet

theorem Strongly.uniformly (h : Strongly I flows u) (v : Velocity) :
    TendstoUniformlyOn (fun n t => flows n t v) (fun t => u t v) atTop I := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [h 0 0 (ε/2) (half_pos hε)] with n hn t ht
  rw [dist_comm,Real.dist_eq]
  exact ((hn t ht).size.bound v).trans_lt (half_lt_self hε)

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
