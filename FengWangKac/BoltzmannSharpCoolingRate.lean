import FengWangKac.BoltzmannSharpCoolingDrift
import FengWangKac.BoltzmannThermalCoolingCeiling

/-! # Positive-time bounds uniform with respect to the initial maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SharpCooling
open LocalMass.Kato LocalMass.Kato.InteriorTrace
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
open Morrey Relaxation Frozen.Portion
variable {X₁ Z₁ U₂ N₁ B₁ B₂ M₁ M₀ a₁ a₂ C₁ c₁ L₁ c₂ T₁ D₂ τ₁ η₂ ε₂ : ℝ}
variable {q₀ q₁ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Partial
variable {j₀ : ℕ} {k₀ : ℝ}

def power (ν₀ κ : ℝ) := ν₀*(3-κ)⁻¹

def upper (ν₀ κ V t : ℝ) := max V ((power ν₀ κ/2*t)^(-(power ν₀ κ)⁻¹))

theorem power_pos (hν : 0 < ν₀) (hk : κ < 3) : 0 < power ν₀ κ :=
  mul_pos hν (inv_pos.mpr (sub_pos.mpr hk))

theorem upper_anti (hν : 0 < ν₀) (hk : κ < 3) (hs : 0 < s) (ht : s ≤ t) :
    upper ν₀ κ V t ≤ upper ν₀ κ V s := by
  have hp := power_pos hν hk
  exact max_le_max le_rfl (Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by simpa using (inv_nonneg.mpr hp.le)))

def Cools (b : Angular) (γ ν₀ κ m R B a₀ ε V : ℝ) (n : ℕ) : Prop :=
  ∀ ⦃T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄, LogSolution b γ u T c C a A L →
    (∀ t ∈ Icc 0 T, Reserve (u t) m R ∧ LogMorrey.AllCuts (u t) κ B ∧
      ∀ s ∈ Ioc (0:ℝ) a₀, Light (u t) s κ ε n) →
    ∀ t ∈ Ioc 0 T, ∀ v, u t v ≤ upper ν₀ κ V t

theorem smoothing (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ + κ = -ν₀) (hκ : κ ∈ Ioo (0:ℝ) 3)
    (hm : 0 < m) (hR : 0 < R) (hB : 1 ≤ B) :
    ∃ n₀ : ℕ, ∃ ε₀ > (0:ℝ), ∀ ⦃a₀ : ℝ⦄, 0 < a₀ → ∃ V ≥ (1:ℝ),
      ∀ ⦃n : ℕ⦄ ⦃ε : ℝ⦄, n₀ ≤ n → ε ≤ ε₀ → Cools b γ ν₀ κ m R B a₀ ε V n := by
  have hν := hb.exponent.1
  have hk := inv_pos.mpr (sub_pos.mpr hκ.2)
  have hk' := inv_mul_cancel₀ (sub_pos.mpr hκ.2).ne'
  obtain ⟨U,j₀,hw,hd⟩ := SharpPeak.Band.choose hν (drain_pos hm hR hb.lower_pos ν₀) R
    (4*b.betaTwo*cost γ κ ν₀ B + 2)
  have hu := hw.pos
  refine ⟨j₀*3,m/(32*U^3*2^κ),by positivity,fun a₀ ha₀ => ?_⟩
  obtain ⟨V,hV,hv⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_neg_atTop hk).eventually (ge_mem_nhds (half_pos ha₀)))).exists
  refine ⟨V,hV,?_⟩
  intro n ε hn hε T c C a A L u hq h t ht v
  have hV' := one_pos.trans_le hV
  have hα := power_pos hν hκ.2
  refine BalanceTail.Cooling.invert ((hq.slice _ (Ioc_subset_Icc_self ht)).density.pos v)
    hV' hα ht.1 (BalanceTail.Cooling.inverse (restrict_solution hq (Ioc_subset_Icc_self ht))
      hb.folded hγ hα hV' ht.1 ?_ v)
  intro r hr w hmax hh
  have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
  obtain ⟨hc,hh',hl⟩ := h _ hr'
  have hy := hV'.trans_le hh
  have hh₁ := (Real.rpow_le_rpow_of_nonpos hV' hh (neg_nonpos.mpr hk.le)).trans hv
  apply drift hγ hb he hκ.1 hk hk' hw hn _ hd (hq.slice r hr') hB hh' hc hmax (hV.trans hh)
    (hl _ ⟨by positivity,by linarith only [hh₁]⟩)
  linarith only [(le_div_iff₀ (by positivity)).mp hε]

end SharpCooling
end FengWangKac.Boltzmann.Continuation.Viscosity
