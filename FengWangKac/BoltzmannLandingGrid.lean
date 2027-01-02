import FengWangKac.BoltzmannLandingProfile
import FengWangKac.BoltzmannRadialPressureGlobal

/-! # Covering a bicone annulus by balls along its axis -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

open RadialPressure

def sites (Z : ℝ) : Finset ℕ := Finset.range (⌊16*Z⌋₊+1)
def posAt (R Z : ℝ) (i : ℕ) : ℝ := i*(R/Z/4)-2*R
def center (x : Velocity) (e : Direction) (R Z : ℝ) (i : ℕ) :=
  x - posAt R Z i • (e:Velocity)

theorem sites_count (hz : 1 ≤ Z) : ((sites Z).card:ℝ) ≤ 17*Z := by
  unfold sites
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ 16*Z by positivity)]

theorem center_close (hR : 0 < R) (hz : 0 < Z) (hi : i ∈ sites Z)
    (x : Velocity) (e : Direction) : ‖center x e R Z i-x‖ ≤ 2*R := by
  have hi' : (i:ℝ) ≤ 16*Z := (Nat.cast_le.mpr
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (Nat.floor_le (by positivity))
  have h := mul_le_mul_of_nonneg_right hi' (show 0 ≤ R/Z/4 by positivity)
  rw [show 16*Z*(R/Z/4) = 4*R by field_simp;ring] at h
  rw [center,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,unit_norm,
    mul_one,Real.norm_eq_abs,posAt,abs_le]
  have hn : 0 ≤ i*(R/Z/4) := by positivity
  constructor <;> linarith

theorem round_axis (hR : 0 < R) (hz : 0 < Z) (hd : |d| ≤ 2*R) :
    ∃ i ∈ sites Z, |d-posAt R Z i| ≤ R/Z/4 := by
  let a := R/Z/4
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨h₀,h₁⟩ := abs_le.mp hd
  have hp : 0 ≤ (d+2*R)/a := div_nonneg (by linarith) ha.le
  have hb : (d+2*R)/a ≤ 16*Z := (div_le_iff₀ ha).mpr (by
    rw [show 16*Z*a = 4*R by unfold a;field_simp;ring];linarith)
  refine ⟨⌊(d+2*R)/a⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hb)),?_⟩
  have h₂ := (le_div_iff₀ ha).mp (Nat.floor_le hp)
  have h₃ := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one ((d+2*R)/a))
  change |d-((⌊(d+2*R)/a⌋₊:ℝ)*a-2*R)| ≤ a
  rw [abs_le]
  constructor <;> linarith

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
