import FengWangKac.BoltzmannSubrateDrift

/-! # Time continuity for bounded observables and their jump characteristics -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

theorem master_product (hw : W.pair.Bounded K) (hi : Integrable F)
    (hm : AEStronglyMeasurable Φ volume) (hb : ∀ V, ‖Φ V‖ ≤ B) :
    Integrable (fun V => F V * master W Φ V) := by
  let P := fun i j V => F V * step W i j Φ V
  have he (i j : Fin n) (h : i < j) : Integrable (P i j) :=
    step_test_integrable hw hi hm hb h.ne
  have hu (V) : F V * master W Φ V = ((n:ℝ)-1)⁻¹ * pairs (fun i j => P i j V) := by
    rw [master,mul_left_comm,pairs_mul _ (F V)]
  simp_rw [hu]
  exact (integrable_pairs he).const_mul _

namespace GaussianDatum

theorem expectation_continuous (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K)
    (hi : ∀ F : Configuration n → ℝ, Integrable F → Integrable (fun V => F V * Φ V)) :
    ContinuousOn (fun t => expectation (hf.boundedFlow hn hw t) Φ) (Ici 0) := by
  let X := hf.boundedFlow hn hw
  intro t ht
  have hx : Tendsto X (𝓝[Ici 0] t) (𝓝 (X t)) :=
    ((particleForm hn hw).continuous (hf.initial n)).continuousWithinAt
  refine dominated_l2 hx (F := fun s V => X s V * Φ V) (f := fun V => X t V * Φ V)
    (hi _ (profile_integrable C hf.decay)).norm ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hi _ (hf.bounded_law hn hw hs).integrable).1
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [(hf.bounded_law hn hw hs).bounds] with V hv
    simp only [X,norm_mul,Real.norm_of_nonneg hv.1,
      Real.norm_of_nonneg (hv.1.trans hv.2)]
    exact mul_le_mul_of_nonneg_right hv.2 (norm_nonneg _)
  intro s _
  filter_upwards with V
  exact fun h => h.mul_const (Φ V)

theorem test_integral (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (ht : 0 ≤ t)
    (hi : ∀ F : Configuration n → ℝ, Integrable F → Integrable (fun V => F V * Φ V)) :
    IntervalIntegrable (fun r => expectation (hf.boundedFlow hn hw r) Φ) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact (hf.expectation_continuous hn hw hi).mono fun _ h => h.1

theorem master_time (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hw' : W'.pair.Bounded D) (ht : 0 ≤ t)
    (hm : AEStronglyMeasurable Φ volume) (hb : ∀ V, ‖Φ V‖ ≤ B) :
    IntervalIntegrable (fun r => expectation (hf.boundedFlow hn hw r) (master W' Φ))
      volume 0 t :=
  hf.test_integral hn hw ht (fun _ hi => master_product hw' hi hm hb)

theorem carre_time (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hw' : W'.pair.Bounded D) (ht : 0 ≤ t)
    (hm : AEStronglyMeasurable Φ volume) (hb : ∀ V, ‖Φ V‖ ≤ B) :
    IntervalIntegrable (fun r => expectation (hf.boundedFlow hn hw r) (carreMean W' Φ))
      volume 0 t :=
  hf.test_integral hn hw ht (fun _ hi => (carre_pairing hw' hi hm hb).1)

end GaussianDatum

end FengWangKac.Boltzmann
