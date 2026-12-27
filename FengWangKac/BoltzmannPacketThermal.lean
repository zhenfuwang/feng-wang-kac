import FengWangKac.BoltzmannPacketTotals

/-! # The moments of a translated Gaussian -/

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
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

theorem thermal_zero (ha : 0 < a) : Totals (thermal a 0) 1 0 (3*a) := by
  have hd := thermal_density ha 0
  have he := (thermal_moments ha).1
  rw [show thermalLaw ha = velocityLaw (thermal a 0) from rfl,velocityLaw_integral hd] at he
  refine ⟨hd.integrable,Integrable.of_integral_ne_zero (he.trans_ne (by positivity)),
    hd.mass,?_,he⟩
  have h := integral_neg_eq_self (μ := volume) (fun v => thermal a 0 v • v)
  have hh (v : Velocity) : thermal a 0 (-v) = thermal a 0 v := by simp [thermal,bell]
  simp only [hh,smul_neg,integral_neg] at h
  ext i
  have hi := congrArg (fun x : Velocity => x i) h
  simp only [PiLp.neg_apply] at hi
  simp only [PiLp.zero_apply]
  linarith only [hi]

theorem Totals.translate (h : Totals f 1 0 A) (w : Velocity) :
    (∫ v, f (v-w) • v) = w ∧ (∫ v, ‖v‖^2 * f (v-w)) = A + ‖w‖^2 := by
  constructor
  · rw [← integral_add_right_eq_self (fun v => f (v-w) • v) w]
    simp_rw [add_sub_cancel_right,smul_add]
    rw [integral_add h.firstInt (h.massInt.smul_const w),integral_smul_const,h.mass,
      h.momentum,one_smul,zero_add]
  · rw [← integral_add_right_eq_self (fun v => ‖v‖^2 * f (v-w)) w]
    have he : (fun v => ‖v+w‖^2*f (v+w-w)) =
        (fun v => (‖v‖^2*f v + 2*⟪w,f v • v⟫_ℝ) + f v*‖w‖^2) := by
      funext v
      rw [add_sub_cancel_right,norm_add_sq_real,real_inner_comm w v,real_inner_smul_right]
      ring
    rw [he]
    have hi := (h.firstInt.const_inner (𝕜 := ℝ) w).const_mul 2
    rw [integral_add (h.energyInt.add'' hi) (h.massInt.mul_const _),
      integral_add h.energyInt hi,integral_const_mul,integral_inner h.firstInt,
      integral_mul_const,h.energy,h.mass,h.momentum,inner_zero_right]
    ring

theorem thermal_totals (ha : 0 < a) (w : Velocity) :
    Totals (thermal a w) 1 w (3*a + ‖w‖^2) := by
  obtain ⟨hp,he⟩ := (thermal_zero ha).translate w
  have eq (v : Velocity) : thermal a 0 (v-w) = thermal a w v := by simp [thermal]
  simp_rw [eq] at he hp
  have hd := thermal_density ha w
  exact ⟨hd.integrable,Integrable.of_integral_ne_zero (he.trans_ne (by positivity)),
    hd.mass,hp,he⟩

end Packets

end FengWangKac.Boltzmann
