import FengWangKac.BoltzmannFocusCriterion

/-! # Radial separation of the translations in an angular band -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem chord (p : Pair) (σ : Direction) :
    ‖shift p σ‖ = Boltzmann.speed p * sin (bend (incoming p) σ / 2) := by
  let e := incoming p
  have ht : 0 ≤ bend e σ := bend_nn _ _
  have hu : bend e σ ≤ π := arccos_le_pi _
  have hc : cos (bend e σ) = dot e σ :=
    cos_arccos (abs_le.mp (abs_dot e σ)).1 (abs_le.mp (abs_dot e σ)).2
  have hs : 0 ≤ sin (bend e σ/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)
  have hh : ‖(σ:Velocity) - (e:Velocity)‖ / 2 = sin (bend e σ / 2) := by
    apply (sq_eq_sq₀ (by positivity) hs).mp
    rw [norm_sub_rev,div_pow,sin_sq_eq_half_sub,two_mul,add_halves,hc,norm_sub_sq_real,
      unit_norm,unit_norm,dot]
    ring
  rw [shift,norm_smul,Real.norm_of_nonneg (div_nonneg (speed_nonneg p) zero_le_two),
    div_mul_eq_mul_div,mul_div_assoc,hh]

theorem half_separation (ha : 0 ≤ a) (hab : a ≤ t) (ht : t ≤ 1) :
    (t-a)/8 ≤ sin (t/2) - sin (a/2) := by
  have hp : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have hq : 2/π ≤ 1 := (div_le_one pi_pos).mpr two_le_pi
  have hs : (t-a)/8 ≤ sin ((t/2-a/2)/2) :=
    (le_trans (by nlinarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hab)] :
      (t-a)/8 ≤ 2/π*((t/2-a/2)/2))
      (mul_le_sin (by linarith) (by linarith [two_le_pi])))
  have hc : 1/2 ≤ cos ((t/2+a/2)/2) :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ t+a by linarith)] :
      1/2 ≤ 1 - 2/π*((t/2+a/2)/2))
      (one_sub_mul_le_cos (by linarith) (by linarith [two_le_pi]))
  rw [sin_sub_sin]
  nlinarith only [mul_le_mul hs hc (by linarith : (0:ℝ) ≤ 1/2)
    (by linarith : 0 ≤ sin ((t/2-a/2)/2))]

def arc (s d r B : ℝ) : Set ℝ :=
  Ioc s (2*s) ∩ {t | |B-d*sin (t/2)| ≤ r}

theorem arc_meas (s d r B : ℝ) : MeasurableSet (arc s d r B) :=
  measurableSet_Ioc.inter (measurableSet_le (by fun_prop) measurable_const)

theorem arc_diam (hs : 0 < s) (hu : 2*s ≤ 1) (hd : 0 < d)
    (ha : a ∈ arc s d r B) (ht : t ∈ arc s d r B) (hat : a ≤ t) :
    t-a ≤ 16*r/d := by
  have h₁ : |B-d*sin (a/2)| ≤ r := ha.2
  have h₂ : |B-d*sin (t/2)| ≤ r := ht.2
  have h := mul_le_mul_of_nonneg_left
    (half_separation (hs.trans ha.1.1).le hat (ht.1.2.trans hu)) hd.le
  exact (le_div_iff₀ hd).mpr (by linarith only [h,(abs_le.mp h₁).2,(abs_le.mp h₂).1])

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
