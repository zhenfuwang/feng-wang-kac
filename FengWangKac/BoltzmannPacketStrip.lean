import FengWangKac.BoltzmannPacketCriterion

/-! # Controlling the angular width of a cap away from grazing -/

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

def strip : Set ℝ := Icc 0 (19/20)
def floorAngle := arccos (19/20)
def arcStrip : Set ℝ := Icc floorAngle (π/2)

theorem floor_pos : 0 < floorAngle := Real.arccos_pos.mpr (by norm_num)
theorem strip_angle (hs : s ∈ strip) : arccos s ∈ arcStrip :=
  ⟨arccos_le_arccos hs.2,arccos_le_pi_div_two.mpr hs.1⟩

theorem arc_sine (ht : t ∈ arcStrip) : 1/4 ≤ sin t := by
  have hl := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ floorAngle by linarith [Real.pi_pos,floor_pos]) ht.2 ht.1
  refine le_trans ?_ hl
  rw [floorAngle,Real.sin_arccos]
  exact le_sqrt_of_sq_le (by norm_num)

theorem arc_width (hs : s ∈ arcStrip) (ht : t ∈ arcStrip) (h : s ≤ t) :
    t-s ≤ 4*(cos s - cos t) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope cos (fun x => -sin x) h
    continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
  have hl := arc_sine (t := u) ⟨hs.1.trans hu.1.le,hu.2.le.trans ht.2⟩
  rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
  linarith only [he,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h.le)]

theorem strip_width (hs : s ∈ strip) (ht : t ∈ strip) :
    |arccos s - arccos t| ≤ 4 * |s-t| := by
  have he : cos (arccos s) = s := cos_arccos (by linarith only [hs.1]) (by linarith only [hs.2])
  have hf : cos (arccos t) = t := cos_arccos (by linarith only [ht.1]) (by linarith only [ht.2])
  rcases le_total s t with h|h
  · have hh := arc_width (strip_angle ht) (strip_angle hs) (arccos_le_arccos h)
    rw [abs_of_nonneg (sub_nonneg.mpr (arccos_le_arccos h)),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    rwa [he,hf] at hh
  have hh := arc_width (strip_angle hs) (strip_angle ht) (arccos_le_arccos h)
  rw [abs_of_nonpos (sub_nonpos.mpr (arccos_le_arccos h)),abs_of_nonneg (sub_nonneg.mpr h),neg_sub]
  rwa [he,hf] at hh

theorem dot_distance (e d σ : Direction) : |dot e σ-dot e d| ≤ ‖(σ:Velocity)-(d:Velocity)‖ := by
  rw [dot,dot,← inner_sub_right]
  simpa only [unit_norm,one_mul] using abs_real_inner_le_norm (e:Velocity) ((σ:Velocity)-(d:Velocity))

end Packets

end FengWangKac.Boltzmann
