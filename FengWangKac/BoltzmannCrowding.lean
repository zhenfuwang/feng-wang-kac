import FengWangKac.BoltzmannDelete

/-! # Collision-invariant localization and its exact price -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

def crowded (ρ τ : ℝ) : Set (Configuration n) := {V | τ ≤ ballMass ρ V}
def sparse (ρ τ : ℝ) : Set (Configuration n) := {V | ballMass ρ V ≤ 2*τ}

theorem crowded_measurable (ρ τ : ℝ) : MeasurableSet (crowded (n := n) ρ τ) :=
  measurableSet_le measurable_const (ballMass_measurable _)

theorem sparse_measurable (ρ τ : ℝ) : MeasurableSet (sparse (n := n) ρ τ) :=
  measurableSet_le (ballMass_measurable _) measurable_const

def ramp (x : ℝ) := min 1 (max 0 (x-1))

theorem ramp_range (x : ℝ) : ramp x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_zero (hx : x₁ ≤ 1) : ramp x₁ = 0 := by
  rw [ramp,max_eq_left (sub_nonpos.mpr hx),min_eq_right zero_le_one]

theorem ramp_one (hx : 2 ≤ x₁) : ramp x₁ = 1 :=
  min_eq_left (le_trans (by linarith only [hx] : 1 ≤ x₁-1) (le_max_right _ _))

theorem ramp_mono : Monotone ramp :=
  fun _ _ he => min_le_min le_rfl (max_le_max le_rfl (sub_le_sub he le_rfl))

theorem ramp_gap (hd : 0 ≤ D) (hx : x₁ ≤ y₁+D) : ramp x₁ ≤ ramp y₁+D := by
  rw [ramp,ramp,← min_add_add_right]
  refine min_le_min (le_add_of_nonneg_right hd) ?_
  rw [← max_add_add_right]
  exact max_le_max (le_add_of_nonneg_right hd) (by linarith only [hx])

def crowdWeight (ρ τ : ℝ) (V : Configuration n) := ramp (ballMass ρ V / τ)

def crowdMask (ρ τ : ℝ) (i j : Fin n) (V : Configuration n) :=
  ramp (occupancy ρ (omitPair i j) V / τ)

theorem crowd_masks (ρ τ : ℝ) (W : Rate) : Masks (n := n) W (crowdMask ρ τ) := by
  intro i j hi
  refine ⟨?_,fun _ => ramp_range _,?_⟩
  · unfold crowdMask ramp
    exact measurable_const.min (measurable_const.max
      (((occupancy_measurable ρ _).div_const _).sub measurable_const))
  intro z
  rw [Rate.particle_target,crowdMask,crowdMask,nextState,omitted_invariant]

theorem crowdWeight_zero (hτ : 0 < τ) (hv : V ∉ crowded ρ τ) : crowdWeight ρ τ V = 0 :=
  ramp_zero ((div_le_one hτ).mpr (not_le.mp hv).le)

theorem crowdWeight_one (hτ : 0 < τ) (hv : V ∉ sparse ρ τ) : crowdWeight ρ τ V = 1 :=
  ramp_one ((le_div_iff₀ hτ).mpr (not_le.mp hv).le)

theorem crowdMask_le (hτ : 0 < τ) (ρ : ℝ) (V : Configuration n) (i j : Fin n) :
    crowdMask ρ τ i j V ≤ crowdWeight ρ τ V :=
  ramp_mono (div_le_div_of_nonneg_right (omit_price ρ V i j).1 hτ.le)

theorem crowdMask_zero (hτ : 0 < τ) (hv : V ∉ crowded ρ τ) (i j : Fin n) :
    crowdMask ρ τ i j V = 0 :=
  ((crowdMask_le hτ ρ V i j).trans_eq (crowdWeight_zero hτ hv)).antisymm (ramp_range _).1

theorem crowd_price (hτ : 0 < τ) (ρ : ℝ) (V : Configuration n) (i j : Fin n) :
    crowdWeight ρ τ V - crowdMask ρ τ i j V ∈
      Icc 0 ((crowded ρ τ).indicator (fun _ => 2/((n:ℝ)*τ)) V) := by
  refine ⟨sub_nonneg.mpr (crowdMask_le hτ ρ V i j),?_⟩
  by_cases hv : V ∈ crowded ρ τ
  · rw [indicator_of_mem hv,sub_le_iff_le_add',← div_div]
    exact ramp_gap (by positivity) (by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (omit_price ρ V i j).2 hτ.le)
  rw [indicator_of_notMem hv,crowdMask_zero hτ hv,crowdWeight_zero hτ hv,sub_self]

end FengWangKac.Boltzmann
