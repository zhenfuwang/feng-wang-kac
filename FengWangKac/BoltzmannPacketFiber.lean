import FengWangKac.BoltzmannPacketInverse

/-! # Quantitative diameter of a fiber of the enlarged matching tube -/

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

theorem tube_zone (hr : 100 ≤ R) (h : (v,w) ∈ tube R 6) : v ∈ zone R := by
  obtain ⟨s,hs,σ,hσ,hv,_⟩ := h
  change ‖v-face R s σ‖ < 6/R at hv
  have hR : 0 < R := by linarith
  have hu : 6/R ≤ R/20 := by rw [div_le_iff₀ hR]; nlinarith
  obtain ⟨ha,hb,hc⟩ := face_bounds hs hR.le hσ
  refine ⟨?_,?_,separated_close hc (D := 6/R) ?_ (by linarith)⟩
  · linarith only [ha,hv,hu,hr,abs_le.mp (abs_norm_sub_norm_le v (face R s σ)) |>.2]
  · have he := abs_le.mp (coord_lip v (face R s σ))
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  rw [norm_sub_rev]
  exact hv.le

theorem sum_distance (v w x y : Velocity) : ‖(v+w)-(x+y)‖ ≤ ‖v-x‖ + ‖w-y‖ := by
  rw [show v+w-(x+y) = (v-x)+(w-y) by abel]
  exact norm_add_le _ _

theorem tube_partner (hr : 100 ≤ R) (h : (v,w) ∈ tube R 6) :
    ‖w-partner R v‖ ≤ 72/R := by
  have hz := tube_zone hr h
  obtain ⟨s,hs,σ,hσ,hv,hw⟩ := h
  change ‖v-face R s σ‖ < 6/R at hv
  change ‖w-face R s (-σ)‖ < 6/R at hw
  have hh := (sum_distance v w _ _).trans (add_le_add hv.le hw.le)
  rw [face_momentum] at hh
  rw [partner,show w - (axis (recover R v - R) - v) = v+w-axis (recover R v-R) by abel]
  refine (close_triangle _ (axis (s-R)) _).trans ((add_le_add hh le_rfl).trans ?_)
  rw [norm_sub_rev,axis_sub,axis_norm,sub_sub_sub_cancel_right]
  refine (add_le_add le_rfl (recover_bound hz (by linarith) hs σ)).trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.le (by norm_num : (0:ℝ) ≤ 10))).trans_eq
    (by ring)

theorem tube_diameter (hr : 100 ≤ R) (h : (v,w) ∈ tube R 6) (h' : (v,ξ) ∈ tube R 6) :
    w ∈ Metric.closedBall ξ (144/R) := by
  rw [Metric.mem_closedBall,dist_eq_norm]
  have hh := tube_partner hr h'
  rw [norm_sub_rev] at hh
  exact (close_triangle _ _ _).trans ((add_le_add (tube_partner hr h) hh).trans_eq (by ring))

end Packets

end FengWangKac.Boltzmann
