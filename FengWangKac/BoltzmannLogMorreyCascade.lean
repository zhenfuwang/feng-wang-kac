import FengWangKac.BoltzmannLogMorreyBridge

/-! # Simultaneous propagation of the weighted critical mass at every radius -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

theorem Plan.cascade (hp : Plan γ κ ν₀ G H C c₀ l B U s p₁ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (ha : a ∈ Ioc (0:ℝ) (1/5)) (hF : ∀ t ∈ Icc (0:ℝ) T, Reservoir (u t) c₀)
    (hB : ∀ t ∈ Icc (0:ℝ) T, AllCuts (u t) κ B)
    (hg₀ : p₁ ≤ n₁)
    (hi : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ (U^(-s)/2) n₁)
    (hh : ∀ t ∈ Icc (0:ℝ) T, Light (u t) a κ (U^(-p₁)) n₁) :
    ∀ r ∈ Ioc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) T, ∀ y,
      sample (CapMass.cap r) (u t) y ≤ (size U y)^(-s)*r^κ := by
  have hf : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  refine descend a ?_
  intro r hr ih t ht y
  obtain ⟨P,Y,δ,R,K,A,L,Q,hw,hP,hR,hy,hprice⟩ := hp.scales y
  have hq := hw.geometry.wide
  have hrr := mul_pos (zero_lt_one.trans_le hw.geometry.radius) hr.1
  rcases le_total a (Q*(R*r)) with h|h
  · have hd := hl.density _ ht.1
    exact larger hd (by linarith : 0 < κ) hr hp.offset hq hR hprice
      (entry hp.offset (hp.positive.trans_le hp.heavy) hg₀ (hh t ht) hd y) h
  have hcoarse : R*r ∈ Icc (2*r) a := ⟨mul_le_mul_of_nonneg_right hR hr.1.le,
    (le_mul_of_one_le_left hrr.le hq).trans h⟩
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hu : 16*L*r ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_right hw.geometry.shift hr.1.le
    have h₂ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hr.1.le hw.geometry.radius) (zero_le_one.trans hq)
    exact h₁.trans (h₂.trans (h.trans (ha.2.trans (by norm_num))))
  refine propagate hl hb hg hν hk he hc hs h₀ hn hw hr.1 hu (h.trans (ha.2.trans (by norm_num))) hy
    (fun _ ht' => hF _ (hsub ht')) (fun _ ht' x => (hB _ (hsub ht') _ hrr x).trans hP)
    ?_ ?_ ht.1
  · intro z hz v hv
    have he' : ‖v-y‖ ≤ 1 := by
      linarith only [hv,h,ha.2]
    refine (ih _ hcoarse z (hsub hz) v).trans
      (mul_le_mul_of_nonneg_right (hp.slow he') (by positivity))
  intro z hz
  exact initial hf hp.offset hp.positive (hp.heavy.trans hg₀) (hi r hr)
    (hp.slow (hz.trans (h.trans (ha.2.trans (by norm_num))))) hr.1

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
