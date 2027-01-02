import FengWangKac.BoltzmannTransverseDecayCoercive
import FengWangKac.BoltzmannDiffusePropagation

/-! # Propagation of a fixed stronger mass exponent, with no entropy hypothesis -/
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
namespace TransverseDecay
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
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}
open RibbonPatch (plate packet_bound)
open CriticalBand (packet sample_packet)
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}

def Propagation (b : Angular) (γ κ B R ε ε₀ ε₁ : ℝ) (n n₁ : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄
    ⦃T a : ℝ⦄, S.Limit φ u → a ∈ Ioc (0:ℝ) (1/5) →
    (∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) a B κ) →
    (∀ t ∈ Icc (0:ℝ) T, Transverse.Bulk (u t) R) →
    (∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁) →
    (∀ t ∈ Icc (0:ℝ) T, Light (u t) a κ ε₁ n₁) →
    ∀ t ∈ Icc (0:ℝ) T, ∀ r ∈ Ioc (0:ℝ) a, Light (u t) r κ ε n

theorem propagate (h₀γ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ₀ = -(γ₀+ν₀)) (hk : 2 < κ₀) (hB : 1 ≤ B) (hR : 1 ≤ R) (hε : 0 < ε) (n : ℕ) :
    ∃ n₁ : ℕ, ∃ ε₀ > (0:ℝ), ∃ ε₁ > (0:ℝ),
      ∀ ⦃γ : ℝ⦄, VerySoft γ → γ₀ ≤ γ →
        Propagation b γ κ₀ B R ε ε₀ ε₁ n n₁ := by
  have hν : ν₀ < 1 := by linarith only [h₀γ.1,hk,he]
  have hκ₀ : κ₀ < 3 := by linarith only [h₀γ.1,hb.exponent.1,he]
  have hk' : 0 < κ₀ := by linarith
  obtain ⟨w₀,hs⟩ := tuning (show κ₀ ∈ Ico (2:ℝ) 3 from ⟨hk.le,hκ₀⟩) hb.exponent.1 n
  obtain ⟨G₀,hg⟩ := charges hb hν
  obtain ⟨M,hM,δ,hδ,hp₀⟩ := Transverse.selection hR
    (by linarith : 1 ≤ 128*B) hk
  obtain ⟨G,hG,hprice⟩ := price hg M (Transverse.toll D M (128*B) κ₀ w₀.n l ν₀)
  have hb' := Diffuse.reduced hb (by norm_num : (0:ℝ) < 1/4)
  have hc : 0 < (M^3)⁻¹ := by positivity
  have hρ : 0 < min δ (1/(2*M)) := lt_min hδ (by positivity)
  obtain ⟨C,hC⟩ := slope_exists w₀.n
  obtain ⟨H,hH⟩ := tilt w₀.n
  obtain ⟨D₀,hD,hslow⟩ := gentle w₀.weight
  have hα : 6*(ν₀/6) = ν₀ := by ring
  obtain ⟨D₁,hc'⟩ := eventually_atTop.1
    (Diffuse.choose_scales w₀ (CapMass.nearCost γ₀ G) H C G B (M^2) hρ hc (half_pos hb'.lower_pos) hb.exponent.1 hα)
  obtain ⟨U,hU,hu⟩ := ((eventually_ge_atTop (max (max D₀ D₁) 2)).and
    (large_cost (sub_pos.mpr hs) hε 1)).exists
  rw [one_mul,neg_sub] at hu
  simp only [max_le_iff] at hU
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := hU
  obtain ⟨n₁,hp⟩ := exists_nat_gt (entryOrder w₀)
  have hU' := hD.trans h₀
  refine ⟨n₁,U^(-w₀.s)/2,by positivity,U^(-entryOrder w₀),by positivity,?_⟩
  intro γ hγ hγ' f S φ u T a hl ha hcuts hF hi hh t ht r hr
  have hkk : -(γ+ν₀) ≤ κ₀ := by linarith only [he,hγ']
  have hg' := zero_lt_one.trans_le hG.size
  refine exit_weight hU' hs hr.1 hu (hl.density _ ht.1)
    (FarDecay.descent_coercive (w₀ := w₀) hl hb' hG hν hk.le hkk hα hc hC hH hB h₂ (hslow h₀)
      ?_ ha hcuts hp.le hi hh r hr t ht)
  intro y hy z a' hz ha' hscale
  obtain ⟨R',K,J,L,Q,Z₁,hrr,hK,hρ',hw⟩ := hc' y (h₁.trans hy) hz ha' hscale
  exact ⟨R',K,J,L,Q,Z₁,hrr,KineticBand.gear hw (le_refl κ₀) (by have := hb.exponent.1; positivity)
    (CapMass.nearCost_nonneg hγ hg'.le) (KineticBand.near_le h₀γ hγ' hg'.le) (zero_le_one.trans hC.size)
    hg' hc hB,fun t ht => coercive hb hG hν hkk hp₀ (hF _ ht) hK hρ' hprice⟩

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
