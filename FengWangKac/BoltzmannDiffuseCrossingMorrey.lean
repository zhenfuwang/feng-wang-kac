import FengWangKac.BoltzmannDiffuseCrossingStrip
import FengWangKac.BoltzmannMassCrossingMorrey

/-! # Uniform chaos on a strip under entropy and unweighted Morrey bounds -/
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
namespace Diffuse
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
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
open Appendix.Regularized
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open MassCrossing

/-- Global continuation on a common strip for an arbitrary entropy budget,
unweighted ball growth of order above two and two velocity moments.
The initial Gaussian constants can vary freely among admissible data. -/
theorem _root_.FengWangKac.Boltzmann.ISV.entropy_morrey_crossing
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (H : ℝ) (hτ : 0 < τ) (w : Velocity) (hW : 1 ≤ W) (hj : 2 < j) :
    ∃ k : ℕ, ∀ N₀ : ℝ,
    ∃ m : ℕ, ∀ N₁ : ℝ, ∃ d > (0:ℝ), ∃ B ≥ (1:ℝ), ∃ V ≥ (1:ℝ),
      ∀ ⦃γ κ Λ C a₁ L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a₁ L) (hγ : VerySoft γ),
        κ = -(γ+ν₀) → 2 < κ → κ ≤ 2+d → ISV.Criterion (unfolded b) γ ν₀ Λ →
        SameMoments f (thermal τ w) → boltzmannEntropy f ≤ H →
        (∀ r ∈ Ioc (0:ℝ) 1, ∀ x, (∫ v in closedBall x r, f v) ≤ W*r^j) →
        moment (2*(k+6)) f ≤ N₀ → moment (2*(m+6)) f ≤ N₁ →
        let Z := particles hf.slice hb.folded hγ
        ∃ q, ISV.Conclusions b γ f C a₁ q Z ∧ Relaxes q (equilibriumDensity f) ∧
          UniformFloor q ∧ UniformChaos Z q ∧
          (∀ t ≥ 0, ∀ r > (0:ℝ), ∀ x, (∫ v in closedBall x r, q t v) ≤ B*r^κ) ∧
          ∀ t > 0, ∀ v, q t v ≤ SharpCooling.upper ν₀ κ V t := by
  obtain ⟨γ₀,h₀,hκ₀,hj'⟩ := anchor hb.exponent.1 hν hj
  obtain ⟨n,k,ε,hε,h⟩ := crossing h₀ hb hκ₀ (by linarith : 2 ≤ W+1)
    H (∫ v, ‖v‖^2 * thermal τ w v) hτ w
  obtain ⟨i,_,hw⟩ := CapMass.MorreyData.choose_order
    (show 0 < -(γ₀+ν₀) by linarith) hj' n
  refine ⟨max k (i+n),fun N₀ => ?_⟩
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hw (M := N₀) hW hε)
  obtain ⟨m,hm⟩ := h N₀ (min a (1/5)) ⟨lt_min ha (by norm_num),min_le_right _ _⟩
  refine ⟨m,fun N₁ => ?_⟩
  obtain ⟨d,hd,B,hB,V,hV,h'⟩ := hm N₁
  refine ⟨min d (-(γ₀+ν₀)-2),lt_min hd (sub_pos.mpr hκ₀),B,hB,V,hV,?_⟩
  intro γ κ Λ C a₁ L f hf hγ he hk hδ hg heq hb' hG hN hN'
  have hkk : κ ≤ -(γ₀+ν₀) := by linarith only [hδ,min_le_right d (-(γ₀+ν₀)-2)]
  have hd' := SharpCooling.density hf.slice
  have hG' : CapMass.Growth f 0 W j := fun r hr _ hu => CapMass.peak_le fun x =>
    (CapMass.sample_ball hd' hr x).trans (hG r ⟨hr,hu⟩ x)
  refine h' hf hγ he hk (by linarith only [hδ,min_le_left d (-(γ₀+ν₀)-2)])
    hg heq ⟨hb',heq.energy.le,?_,?_⟩ (BalanceTail.Cooling.moment_below hf.slice hN (le_max_left _ _)) hN'
  · rw [add_sub_cancel_right]
    exact weaken hG' hW (hkk.trans hj'.le)
  intro r hr x
  have hr' : r ≤ 1 := (hr.2.trans (min_le_right _ _)).trans (by norm_num)
  have hmo := BalanceTail.Cooling.lower_moment hf.slice (by omega : 0 < 2*(max k (i+n)+6))
    hN (by omega : i+n ≤ 2*(max k (i+n)+6))
  have hw' := ha' (show r ∈ Ioc (0:ℝ) a from ⟨hr.1,hr.2.trans (min_le_left _ _)⟩)
  exact ((hw' hd' (fun s hs _ hu => hG' s hs hs.le hu) hmo).mass x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr.1 hr' hkk) hε.le)

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
