import FengWangKac.BoltzmannPacketCapArea

/-! # Angular diameter for a velocity ball as seen from a collision sphere -/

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
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}

def hits (p : Pair) (S : Set Velocity) := {σ : Direction | dot (incoming p) σ ∈ strip ∧
  ((outgoing p σ).1 ∈ S ∨ (outgoing p σ).2 ∈ S)}

theorem hits_meas (p : Pair) (hs : MeasurableSet H₁) : MeasurableSet (hits p H₁) := by
  have hm : Measurable (outgoing p) :=
    continuous_outgoing.measurable.comp (measurable_const.prodMk measurable_id)
  exact ((measurable_dot _) (show MeasurableSet strip from measurableSet_Icc)).inter
    ((hm.fst hs).union (hm.snd hs))

theorem output_distance (p : Pair) (σ d : Direction) :
    ‖(outgoing p σ).1 - (outgoing p d).1‖ = speed p / 2 * ‖(σ:Velocity)-(d:Velocity)‖ ∧
    ‖(outgoing p σ).2 - (outgoing p d).2‖ = speed p / 2 * ‖(σ:Velocity)-(d:Velocity)‖ := by
  have h : ‖shift p σ - shift p d‖ = speed p / 2 * ‖(σ:Velocity)-(d:Velocity)‖ := by
    rw [shift,shift,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (div_nonneg (speed_nonneg p) two_pos.le)]
  rw [outgoing_shift,outgoing_shift]
  simpa only [add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,norm_sub_rev (shift p d)] using
    (And.intro h h)

theorem aperture (hr : 0 < R) (hs : R ≤ speed p) (hv : v ∈ Metric.closedBall z (A/R))
    (hw : w ∈ Metric.closedBall z (A/R))
    (he : ‖v-w‖ = speed p / 2 * ‖(σ:Velocity)-(d:Velocity)‖) :
    ‖(σ:Velocity)-(d:Velocity)‖ ≤ 4*A / R^2 := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hv hw
  rw [norm_sub_rev] at hw
  have hh := (close_triangle v z w).trans (add_le_add hv hw)
  rw [he,← add_div,le_div_iff₀ hr] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right hs
    (show 0 ≤ R * ‖(σ:Velocity)-(d:Velocity)‖ by positivity)]

theorem hit_mass (hb : PowerAngles b β ν₀ (π/2) l D) (hr : 0 < R) (hs : R ≤ speed p)
    (ha : 0 ≤ A) (z : Velocity) :
    rays b (incoming p) (hits p (Metric.closedBall z (A/R))) ≤
      ENNReal.ofReal (128*stripBound ν₀ D*(4*A / R^2)^2) := by
  let U := Metric.closedBall z (A/R)
  let S := {σ : Direction | dot (incoming p) σ ∈ strip ∧ (outgoing p σ).1 ∈ U}
  let T := {σ : Direction | dot (incoming p) σ ∈ strip ∧ (outgoing p σ).2 ∈ U}
  have hu : hits p U ⊆ S ∪ T := fun _ h =>
    h.2.elim (fun hx => Or.inl ⟨h.1,hx⟩) (fun hx => Or.inr ⟨h.1,hx⟩)
  have h₁ := patch_area (S₁ := S) hb (incoming p) (by positivity : 0 ≤ 4*A/R^2)
    (fun _ h => h.1) (fun σ hσ d hd => aperture hr hs hσ.2 hd.2 (output_distance p σ d).1)
  have h₂ := patch_area (S₁ := T) hb (incoming p) (by positivity : 0 ≤ 4*A/R^2)
    (fun _ h => h.1) (fun σ hσ d hd => aperture hr hs hσ.2 hd.2 (output_distance p σ d).2)
  refine (measure_mono hu).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  have := stripBound_pos hb
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

end Packets

end FengWangKac.Boltzmann
