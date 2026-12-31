import FengWangKac.BoltzmannHSUxChaos
import FengWangKac.BoltzmannPacketSchwartzCost
import FengWangKac.BoltzmannAngularPowers
import FengWangKac.BoltzmannBackwardAngle

/-! # Large relative speed on the outgoing tube and angular loss control -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem speed_lower (hr : 100 ≤ R) (hp : p ∈ tube R 6) : 1 ≤ speed p := by
  obtain ⟨s,hs,σ,_,hv,hw⟩ := hp
  have hR : 0 < R := by linarith
  have hi : ‖face R s σ - face R s (-σ)‖ = s+R := by
    have h := speed_outgoing (axis s,axis (-R)) σ
    rw [axis_outgoing hs hR.le,axis_speed hs hR.le] at h
    exact h
  have hl := norm_sub_le_norm_sub_add_norm_sub (face R s σ) p.1 (face R s (-σ))
  rw [hi,norm_sub_rev _ p.1] at hl
  change 1 ≤ ‖p.1-p.2‖
  have hu : 6/R ≤ 1 := (div_le_iff₀ hR).mpr (by linarith)
  linarith only [hu,hr,hs.1,hv,hw,hl,norm_sub_le_norm_sub_add_norm_sub p.1 p.2 (face R s (-σ))]

def fee (L R : ℝ) := 3*L*(1+(3*R)^2)

theorem angular_cost (hγ : VerySoft γ) (hL : 0 ≤ L)
    (hr : 100 ≤ R) (hp : p ∈ tube R 6) (b : Angular) (σ : Direction) :
    full b γ (p,σ) * (3*L*pairSize p*speed p*‖shift p σ‖) ≤
      fee L R * powerWeight b 1 (dot (incoming p) σ) := by
  have hs := speed_lower hr hp
  have hs' := zero_lt_one.trans_le hs
  have hq := rpow_le_one_of_one_le_of_nonpos hs (by linarith [hγ.2] : γ+2 ≤ 0)
  have hi := shift_le_deflection p σ
  have hc : 0 ≤ pairSize p := (pairSize_pos _).le
  have he : pairSize p ≤ 1+(3*R)^2 := add_le_add_left (tube_energy hr p hp) _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 3*L*pairSize p*speed p)) ((full b γ).nonneg _)).trans ?_
  have hx : 3*L*pairSize p*(speed p)^(γ+2) ≤ fee L R :=
    (mul_le_of_le_one_right (by positivity) hq).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hh := mul_le_mul_of_nonneg_right hx (powerWeight_nonneg b 1 (dot (incoming p) σ))
  rw [full_eq hs'.ne',deflection]
  rw [rpow_add hs',rpow_two] at hh
  simp only [powerWeight,rpow_one] at hh ⊢
  simp only [cosine,dot] at hh ⊢
  linarith only [hh]

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
