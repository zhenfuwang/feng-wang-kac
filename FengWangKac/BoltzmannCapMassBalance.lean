import FengWangKac.BoltzmannCapMassShell
import FengWangKac.BoltzmannHSEagReversal
import FengWangKac.BoltzmannProductMirror

/-! # Exact cancellation of the truncated energy away from the boundary -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

theorem centered_energy (x : Velocity) (p : Pair) (σ : Direction) :
    ‖(outgoing p σ).1-x‖^2+‖(outgoing p σ).2-x‖^2 =
      ‖p.1-x‖^2+‖p.2-x‖^2 := by
  have he := energy_outgoing p σ
  unfold energy at he
  have hm := congrArg (fun z => ⟪z,x⟫_ℝ) (momentum p σ)
  simp only [inner_add_left] at hm
  simp only [norm_sub_sq_real]
  linarith only [he,hm]

def combined (r : ℝ) (x : Velocity) (p : Pair) (σ : Direction) :=
  move (cap r) x p σ + move (cap r) x p.swap (-σ)

theorem combined_eq (r : ℝ) (x : Velocity) (p : Pair) (σ : Direction) :
    combined r x p σ =
      (cap r ((outgoing p σ).1-x)+cap r ((outgoing p σ).2-x)) -
        (cap r (p.1-x)+cap r (p.2-x)) := by
  simp only [combined,move,LocalMass.gain,outgoing_swap,Prod.fst_swap]
  ring

theorem boundary_first (hr : 0 < r) (hd : speed p ≤ d) (hn : combined r x p σ ≠ 0) :
    p.1 ∈ shell x r (2*d) := by
  have h₀ := (speed_nonneg _).trans hd
  have h₁ := abs_norm_sub_norm_le (p.1-x) (p.2-x)
  rw [sub_sub_sub_cancel_right] at h₁
  obtain ⟨ha,hb⟩ := abs_le.mp (h₁.trans hd)
  have h₂ := abs_norm_sub_norm_le ((outgoing p σ).1-x) (p.1-x)
  have h₃ := abs_norm_sub_norm_le ((outgoing p σ).2-x) (p.2-x)
  rw [sub_sub_sub_cancel_right,show (outgoing p σ).1-p.1 = shift p σ by
    rw [outgoing_shift]; simp] at h₂
  rw [sub_sub_sub_cancel_right,show (outgoing p σ).2-p.2 = -shift p σ by
    rw [outgoing_shift]; simp, norm_neg] at h₃
  obtain ⟨hc,hd'⟩ := abs_le.mp (h₂.trans ((shift_le_speed _ _).trans hd))
  obtain ⟨he,hf⟩ := abs_le.mp (h₃.trans ((shift_le_speed _ _).trans hd))
  change |‖p.1-x‖-r| ≤ 2*d
  by_contra! hh
  apply hn
  rw [combined_eq]
  rcases lt_abs.mp hh with h|h
  · rw [cap_zero hr (by linarith), cap_zero hr (by linarith),cap_zero hr (by linarith),
      cap_zero hr (by linarith)]
    ring
  rw [cap_inside hr (by linarith),cap_inside hr (by linarith),cap_inside hr (by linarith),
    cap_inside hr (by linarith)]
  have ht := congrArg (fun a : ℝ => a/r^2) (centered_energy x p σ)
  simp only [add_div] at ht
  linarith only [ht]

theorem boundary_both (hr : 0 < r) (hd : speed p ≤ d) (hn : combined r x p σ ≠ 0) :
    p.1 ∈ shell x r (2*d) ∧ p.2 ∈ shell x r (2*d) := by
  refine ⟨boundary_first hr hd hn,?_⟩
  have hd' : speed p.swap ≤ d := (norm_sub_rev p.2 p.1).trans_le hd
  have hn' : combined r x p.swap (-σ) ≠ 0 := by
    rw [combined,Prod.swap_swap,neg_neg,add_comm]
    exact hn
  exact boundary_first (p := p.swap) (σ := -σ) hr hd' hn'

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
