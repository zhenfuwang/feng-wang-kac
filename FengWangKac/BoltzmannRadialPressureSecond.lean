import FengWangKac.BoltzmannRadialPressureShift
import FengWangKac.BoltzmannAppendixRegularPath

/-! # Transport of the polynomial second difference class under Euclidean isometries -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

open Decay

def factor (o : Velocity) := 2*‖o‖+1

theorem decay_move (o : Velocity) (O : Orthogonal) (k : ℕ) (v : Velocity) :
    Decay.tail k (move o O v) ≤ factor o ^ k * Decay.tail k v := by
  have h := bracket_le_dist_add (O v) (move o O v)
  have he : bracket (O v) = bracket v := by simp [bracket]
  rw [he,show O v - move o O v = O o - o by unfold move; rw [map_sub]; abel] at h
  have hn := norm_sub_le (O o) o
  rw [O.norm_map] at hn
  have hh : bracket v ≤ factor o * bracket (move o O v) := by
    unfold factor
    linarith only [h,hn,mul_le_mul_of_nonneg_left
      (bracket_ge_one (move o O v)) (norm_nonneg o)]
  rw [Decay.tail,Decay.tail,← div_eq_mul_inv,le_div_iff₀ (pow_pos (bracket_pos v) _),
    inv_mul_le_iff₀ (pow_pos (bracket_pos _) _),mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (bracket_pos v).le hh k

theorem move_add (o v x : Velocity) (O : Orthogonal) :
    move o O (v+x) = move o O v + O x := by
  simp only [move,map_sub,map_add]
  abel

theorem inc_move (o : Velocity) (O : Orthogonal) (x : Velocity) (f : Velocity → ℝ) :
    inc x (f ∘ move o O) = inc (O x) f ∘ move o O := by
  funext v
  simp only [inc,Function.comp_apply,move_add]

theorem second_move (o : Velocity) (O : Orthogonal) (hf : Second n f L) :
    Second n (f ∘ move o O) (L * factor o ^ n) := by
  have hh (v : Velocity) : L * Decay.tail n (move o O v) ≤ L * factor o ^ n * Decay.tail n v :=
    (mul_le_mul_of_nonneg_left (decay_move o O n v) hf.nonneg).trans_eq (mul_assoc _ _ _).symm
  refine ⟨hf.continuous.comp (by unfold move; fun_prop),
    fun v => (hf.value _).trans (hh _),?_,?_⟩
  · intro x hx v
    have hp := hf.first (show ‖O x‖ ≤ 1 by simpa using hx) (move o O v)
    rw [inc_move,Function.comp_apply]
    rw [O.norm_map] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (hh _) (norm_nonneg _))
  intro x y hx hy v
  have hp := hf.second (show ‖O x‖ ≤ 1 by simpa using hx)
    (show ‖O y‖ ≤ 1 by simpa using hy) (move o O v)
  rw [inc_move,inc_move,Function.comp_apply]
  rw [O.norm_map,O.norm_map] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hh _) (norm_nonneg _)) (norm_nonneg _))

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
