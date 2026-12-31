import FengWangKac.BoltzmannHSLpForced

/-! # Linearity in the angular component and a uniform residual estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Adds

theorem rate_eq (h : Adds b b₁ b' ε) (γ : ℝ) (p : Pair) (σ : Direction) :
    full b' γ (p,σ) = full b γ (p,σ) + ε * full b₁ γ (p,σ) := by
  by_cases hp : speed p = 0
  · simp [full,isotropic,hp]
  simp_rw [full_eq hp,h (cosine p σ)]
  ring

theorem pair_eq (h : Adds b b₁ b' ε) (hb : b.Folded) (hc : b₁.Folded)
    (hf : Second (2*4) f M) (hg : Second (2*4) g L) (γ : ℝ) (p : Pair) :
    Decay.paired (full b' γ) f g p =
      Decay.paired (full b γ) f g p + ε * Decay.paired (full b₁ γ) f g p := by
  have he (σ : Direction) : Decay.flux (full b' γ) f g p σ =
      Decay.flux (full b γ) f g p σ + ε * Decay.flux (full b₁ γ) f g p σ := by
    unfold Decay.flux
    rw [h.rate_eq]
    ring
  have hi := hf.flux_int hg hb (γ := γ) (fun _ => le_rfl) p
  have hj := hf.flux_int hg hc (γ := γ) (fun _ => le_rfl) p
  unfold Decay.paired
  simp_rw [he]
  rw [integral_add hi (hj.const_mul ε),integral_const_mul]
  ring

theorem collision_eq (h : Adds b b₁ b' ε) (hb : b.Folded) (hc : b₁.Folded)
    (hf : Second (2*4) f M) (hg : Second (2*4) g L) (hγ : VerySoft γ) (v : Velocity) :
    collision (full b' γ) f g v =
      collision (full b γ) f g v + ε * collision (full b₁ γ) f g v := by
  have hi := hf.paired_int hg hb hγ (fun _ => le_rfl) le_rfl v
  have hj := hf.paired_int hg hc hγ (fun _ => le_rfl) le_rfl v
  unfold collision
  simp_rw [h.pair_eq hb hc hf hg γ]
  rw [integral_add hi (hj.const_mul ε),integral_const_mul]

theorem angular_distance (h : Adds b b₁ b' ε) (hb : b.Folded) (hc : b₁.Folded)
    (hf : Second (2*4) f M) (hn : ∀ v, 0 ≤ f v) (hγ : VerySoft γ) (hε : 0 ≤ ε) :
    velocityL1 (collision (full b' γ) f f) (collision (full b γ) f f) ≤
      ε * (mixedPrice b₁ γ M * (M * ∫ v, tail 8 v)) := by
  have hd : (∫ v, |f v|) ≤ M * ∫ v, tail 8 v := by
    rw [← integral_const_mul]
    exact integral_mono (hf.integrable (by decide)).abs
      ((tail_int (by decide : 4 ≤ 8)).const_mul _) hf.value
  simp only [velocityL1,h.collision_eq hb hc hf hf hγ,add_sub_cancel_left,
    abs_mul,abs_of_nonneg hε]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((mixed hf hn hc hγ f M hf).trans
    (mul_le_mul_of_nonneg_left hd (mixedPrice_nonneg _ _ hf.nonneg))) hε

end Adds

end Continuation.Viscosity
end FengWangKac.Boltzmann
