import FengWangKac.BoltzmannCoerciveOutgoing

/-! # A small change transfers the contrast to lower velocities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

theorem small_change (hx : 0 < x) (hy : 0 < y)
    (hu : c ≤ u₀) (hu' : c ≤ u₁) (hv : Small B δ ρ v₀ v₁) (hw : Small B δ ρ w₀ w₁)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hδ' : 4*δ ≤ 1) (hr : 0 ≤ ρ) (hB : distance x y ≤ B)
    (he : y*u₁ = v₁*w₁) (hm : max x y ≤ ρ)
    (hd : distance (x*u₀) (v₀*w₀) < δ*distance x y) :
    c*δ^2*contrast x y ≤ 2*ρ*contrast u₀ u₁ ∨
    c*δ^2*contrast x y ≤ 2*ρ*contrast v₀ v₁ ∨ c*δ^2*contrast x y ≤ 2*ρ*contrast w₀ w₁ := by
  have h₁ := hc.trans_le hu
  have h₂ := hc.trans_le hu'
  have he' := partner_max hu hu' hx hy
  rw [he] at he'
  have h₃ := he'.trans (ratio_max (mul_pos hx h₁) (mul_pos hv.left hw.left)
    (mul_pos hv.right hw.right) (hd.le.trans (mul_le_mul_of_nonneg_left hB hδ)))
  have hδ₁ : δ ≤ 1 := by linarith
  rcases (dist_split hx hy h₁ h₂ hv.left hv.right hw.left hw.right he hδ').resolve_left
    hd.not_ge with H|H|H
  · refine Or.inl (compare hx hy h₁ h₂ hδ hδ₁ hr ?_ hc.le H)
    rw [mul_comm ρ]
    exact mul_le_mul (le_max_of_le_left hu) hm (le_max_of_le_left hx.le)
      (le_max_of_le_left h₁.le)
  · exact Or.inr (Or.inl (outgoing_control hx hy hv hw hc.le hδ hδ₁ hr h₃ H))
  rw [mul_comm v₀,mul_comm v₁] at h₃
  exact Or.inr (Or.inr (outgoing_control hx hy hw hv hc.le hδ hδ₁ hr h₃ H))

end HardRelaxation

end FengWangKac.Boltzmann
