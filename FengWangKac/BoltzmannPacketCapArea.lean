import FengWangKac.BoltzmannPacketCapAverage

/-! # A quadratic cap estimate from the singular angular marginal -/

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

def stripBound (ν D : ℝ) := D * floorAngle^(-1-ν)

theorem stripBound_pos (hb : PowerAngles b β ν₀ (π/2) l D) :
    0 < stripBound ν₀ D := mul_pos hb.upper_pos (Real.rpow_pos_of_pos floor_pos _)

theorem strip_total (hb : PowerAngles b β ν₀ (π/2) l D) (e : Direction) :
    rays b e {σ | dot e σ ∈ strip} ≤ ENNReal.ofReal (stripBound ν₀ D * (π/2)) := by
  have h := (rays_bounds hb e floor_pos measurableSet_Icc (Subset.refl _)).2
  refine le_trans (measure_mono (fun _ hx => strip_angle hx)) (h.trans ?_)
  rw [Real.volume_Icc,ENNReal.ofReal_mul (stripBound_pos hb).le]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (sub_le_self _ floor_pos.le)) _

theorem arcWindow_mass (hb : PowerAngles b β ν₀ (π/2) l D) (e : Direction) (c r : ℝ) :
    rays b e (directions e (arcWindow c r)) ≤ ENNReal.ofReal (stripBound ν₀ D * (8*r)) := by
  refine (rays_bounds hb e floor_pos (arcWindow_meas c r) inter_subset_left).2.trans ?_
  rw [ENNReal.ofReal_mul (stripBound_pos hb).le]
  apply mul_le_mul_left'
  refine (measure_mono inter_subset_right).trans ?_
  rw [Real.volume_Icc,show arccos c+4*r - (arccos c-4*r) = 8*r by ring]

theorem cap_area (hb : PowerAngles b β ν₀ (π/2) l D) (hc : dot e d ∈ strip) (hr : 0 ≤ r) :
    rays b e (cap e d r) ≤ ENNReal.ofReal (64*stripBound ν₀ D*r^2) := by
  have hx := cap_average hc b r
  have hu := hx.trans (mul_le_mul_left' (arcWindow_mass hb pole _ _) _)
  have hp := stripBound_pos hb
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r),
    show 2*r*(stripBound ν₀ D*(8*r)) = 64*stripBound ν₀ D*r^2 * (1/4) by ring,
    ENNReal.ofReal_mul (by positivity)] at hu
  exact (ENNReal.mul_le_mul_right (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/4)).ne'
    ENNReal.ofReal_ne_top).mp hu

theorem patch_area (hb : PowerAngles b β ν₀ (π/2) l D) (e : Direction) (hr : 0 ≤ r)
    (hs : ∀ σ ∈ S₁, dot e σ ∈ strip)
    (hd : ∀ σ ∈ S₁, ∀ d ∈ S₁, ‖(σ:Velocity)-(d:Velocity)‖ ≤ r) :
    rays b e S₁ ≤ ENNReal.ofReal (64*stripBound ν₀ D*r^2) := by
  rcases S₁.eq_empty_or_nonempty with h|⟨d,h⟩
  · rw [h,measure_empty]; exact zero_le _
  exact (measure_mono (t := cap e d r) (fun σ hσ => ⟨hs σ hσ,hd σ hσ d h⟩)).trans (cap_area hb (hs d h) hr)

end Packets

end FengWangKac.Boltzmann
