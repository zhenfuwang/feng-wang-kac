import FengWangKac.BoltzmannTiltMixSector

/-! # A cutoff uniform budget for the entropy against the clock marginals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

def sectorPrice (n : ℕ) (b : Angular) (P L₀ C₀ a R L B K d s C d₀ t L₁ : ℝ) :=
  2*(2*(n:ℝ)⁻¹ + (smallPrice n b P L₀ C₀ a (tailLevel C₀ a) R d₀ +
    actionBudget L B a K d s C d₀ b)*t + d₀/s) +
    (n:ℝ)⁻¹ * (Dimer.momentCost (2*L₁) * R^6)

theorem Approx.sector_bound (h : Approx W L f Q (tailError R B ε) K)
    (hz : Combination W₀ W W' 1 1) (hn : 2 ≤ n)
    (h₀ : W₀.pair.Bounded M₀) (hw₀ : ∀ z, W₀ z ≤ full b₀ γ z)
    (hu : SoftPart b₀ γ W' D) (hs : SmallChanges W') (hγ : VerySoft γ)
    (hf : LogSlice f c C₀ a A L₀) (hP : 0 ≤ B₀)
    (hj : CenteredPrice b₀ γ c C₀ a L₀ (tailLevel C₀ a) B₀)
    (hc : 0 ≤ C) (hm : SmallMotion Q C) (hq : Controlled Q R L₁ B₁)
    (hw : Window n L t) (ht : t ≤ 1) (hb : 8*(speed n L*t)*B₁ ≤ 1)
    (hl : Dimer.level n ≤ R^2) (hp : 0 < s) (hB : 0 ≤ B)
    (hh : 4*(n:ℝ)⁻¹ + startPrice b₀ L₀ C₀ a * t ≤ d₀) (hτ : speed n L*t ≤ d₀)
    (hd : 1 ≤ n*d) (hd' : d₀ ≤ d) (he : ε ≤ d) (hr : tailBudget R C₀ a ≤ d₀) :
    let Y := (particleForm hn h₀).flow t (hf.datum.low n)
    let G := tensorDensity (N := n) (mixture f Q (speed n L*t))
    EntropyPair Y G ∧ normalizedEntropy Y G ≤
      sectorPrice n b₀ B₀ L₀ C₀ a R L B K d s C d₀ t L₁ := by
  have hx := hf.datum.low_law hf.density hf.bounds hn
  have hS := lowEnergy_sector (tailLevel C₀ a) n
  have hi := (initial_budget hf hn hγ b₀ hw.time).trans hh
  obtain ⟨hz₁,hz₂⟩ := h.comparison hz hn h₀ hu.bounded hS hx hw ht hc hm hγ hu.folded hw₀
    hs hf hi hτ hp hB hd hd' he (hr.trans hd')
    (fun _ hy hg => small_flux hf hγ hP hj hu hs hn hy hg hr)
  obtain ⟨hg₁,hg₂⟩ := h.sector_mixture hf.bounds (hw.mem (right_mem_Icc.mpr hw.time))
    hq hb hn hl hS (hx.flow hS hn h₀ hw.time) hz₁
  have hi' := (hf.datum.low_initial hf.density hn).trans
    (mul_le_mul_of_nonneg_left (tail_exp_inv (show 0 < n by omega)) two_pos.le)
  refine ⟨hg₁,hg₂.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ two_pos.le) le_rfl)⟩
  exact hz₂.trans (add_le_add (add_le_add hi' le_rfl) le_rfl)

end Tilt

end Matching

end FengWangKac.Boltzmann
