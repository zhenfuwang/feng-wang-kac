import FengWangKac.BoltzmannFreeConeDescent

/-! # From short exceedance intervals to pointwise cone bounds -/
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
namespace FreeCone
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}

def Caps (u : ℝ → Velocity → ℝ) (T H ν₀ κ ε : ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (T-H*r^ν₀) T, CapMass.path u r t ≤ ε*r^κ

theorem attenuation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hH : 0 < H) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ T > (0:ℝ), (∀ᶠ r in 𝓝[>] (0:ℝ), Quiet u T H ν₀ κ r δ) →
      Caps u T (H/2) ν₀ κ ε := by
  have hn := hb.exponent.1
  obtain ⟨G,hg⟩ := charges hb hu
  let α := ν₀/12
  have hα : 0 < α := by unfold α; positivity
  let η := min (ε/2) 1
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by positivity) one_pos,min_le_right _ _⟩
  have hη' := hη.1
  let H₀ := min H (H/2*2^ν₀)
  have h₀ : H/2 < H₀ := lt_min (by linarith)
    (lt_mul_of_one_lt_right (by positivity) (Real.one_lt_rpow (by norm_num) hn))
  let C := speed γ G κ α
  have hC : 0 < C := speed_pos S.soft (zero_lt_one.trans_le hg.size) hα κ
  let d := min (H₀-H/2) (η/2/C)
  have hd : 0 < d := lt_min (sub_pos.mpr h₀) (by positivity)
  have hd' : H/2+d ≤ H₀ := by linarith only [show d ≤ H₀-H/2 from min_le_left _ _]
  have hc : d*C ≤ η/2 := (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨η*d/4,by positivity,?_⟩
  intro T hT hw
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), 16^6*r ≤ 1 ∧ H*r^ν₀ ≤ T ∧ Quiet u T H ν₀ κ r (η*d/4) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/16^6 by positivity),small_cost hn hT H,hw]
      with r hr ht hq
    exact ⟨by linarith only [hr.2],ht,hq⟩
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  change 0 < a at ha
  let X := (a^(κ+α))⁻¹
  have hX : 0 < X := by unfold X; positivity
  have hb' := descent hl hb hg hu he hk (by unfold α; ring : 6*(α+α) = ν₀)
    hH hη (min_le_left _ _) (min_le_right _ _) hd hd' hc ha hX (inv_mul_cancel₀
      (by positivity : a^(κ+α) ≠ 0)) (fun _ hr => hh hr)
  filter_upwards [Ioc_mem_nhdsGT ha,small_cost hα one_pos X] with r hr h₁
  intro t ht
  have hw' : wall X α r ≤ 2 := by unfold wall; linarith
  have hr' := hr.1
  exact (hb' r hr t ht).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hw' hη'.le).trans (by
      linarith only [show η ≤ ε/2 from min_le_left _ _])) (by positivity))

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
