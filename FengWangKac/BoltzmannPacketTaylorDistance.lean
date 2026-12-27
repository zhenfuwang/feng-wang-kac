import FengWangKac.BoltzmannPacketTimeCost

/-! # Total variation control from the first-order expansion at a single endpoint -/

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
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

open Tilt

theorem taylor_distance (hf : PositiveDensity f) (ht : 0 < T)
    (hu : ∀ t ∈ Icc (0:ℝ) T, PositiveDensity (u t))
    (he : QuadraticStart b γ f u T M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) T, Close (velocityLaw (u t)) (velocityLaw f) (B*t) := by
  have hT : T ∈ Icc (0:ℝ) T := ⟨ht.le,le_rfl⟩
  have hg := hu T hT
  have hd := he.remainder T hT
  let P := fun v => firstError b γ f (u T) T v + |u T v - f v|
  have hi : Integrable P := hd.integrable.add ((hg.integrable.sub hf.integrable).abs)
  have hp : 0 ≤ ∫ v, P v := integral_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hM := he.nonneg
  refine ⟨M*T + (∫ v, P v)/T,by positivity,?_⟩
  intro t h
  have ht' := (hu t h).integrable
  have hd' := he.remainder t h
  refine close_of_l1 ht' (ae_of_all _ fun v => ((hu t h).pos v).le) hf.integrable
    (ae_of_all _ fun v => (hf.pos v).le) ?_
  have ha := h.1
  have hb (v : Velocity) : |t*softQ b γ f v| ≤ t/T*P v := by
    have hx : |T*softQ b γ f v| ≤ P v := by
      unfold P firstError
      conv_lhs => rw [show T*softQ b γ f v = (u T v-f v)-(u T v-(f v+T*softQ b γ f v)) by ring]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    rw [abs_mul,abs_of_nonneg ht.le] at hx
    rw [abs_mul,abs_of_nonneg ha]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx (div_nonneg ha ht.le))
    field_simp
  have hi' := hi.const_mul (t/T)
  refine (integral_mono ((ht'.sub' hf.integrable).abs) (hd'.integrable.add'' hi') ?_).trans ?_
  · intro v
    unfold firstError
    refine (abs_sub_le _ (f v+t*softQ b γ f v) _).trans (add_le_add le_rfl ?_)
    simpa using hb v
  rw [integral_add hd'.integrable hi',integral_const_mul]
  refine (add_le_add hd'.le le_rfl).trans ?_
  calc
    _ ≤ M*T*t + t/T*(∫ v, P v) := by
      have hx := mul_le_mul_of_nonneg_left h.2 (mul_nonneg hM ha)
      linarith
    _ = _ := by ring

end Packets

end FengWangKac.Boltzmann
