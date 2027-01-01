import FengWangKac.BoltzmannBalanceTailWindow

/-! # A regularity interval of explicit power length from the starting distribution -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}

theorem Window.hold (h : Window b u γ ν₀ l R B K P X V₀ (Fisher.information f) n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2)
    (hp : 3 < P*(3+γ+ν₀)) (hs : 0 < s)
    (hi : Decay (u s) P (X/2^P)) (ht : s ≤ T)
    (hd : T-s ≤ duration b γ P K X V₀) :
    Decay (u T) P X ∧ LocallyBounded u T := by
  have hP : 0 < P := by linarith only [h.power]
  have hr : ∀ t ∈ Icc s T, LocallyBounded u t := by
    by_contra! hh
    obtain ⟨y,hy,hn⟩ := hh
    have hz : IsCompact (Icc s T ∩ singular u) :=
      isCompact_Icc.inter_right (WeightedEndpoint.singular_closed hl hb)
    obtain ⟨t,⟨hu,hw⟩,hm⟩ := hz.exists_isLeast ⟨y,hy,hs.trans_le hy.1,hn⟩
    have ht' : s < t := hu.1.lt_of_ne fun he =>
      hw.2 (he ▸ hi.regular hl hb hc hs hP hp)
    apply hw.2
    refine (h.through hl hb hs ht' hi ((sub_le_sub_right hu.2 _).trans hd) ?_).regular
      hl hb hc hw.1 hP hp
    intro z hZ
    by_contra hh'
    exact hZ.2.not_ge (hm (show z ∈ Icc s T ∩ singular u from
      ⟨⟨hZ.1,hZ.2.le.trans hu.2⟩,hs.trans_le hZ.1,hh'⟩))
  exact ⟨h.before hl hb hs ht hi hd hr,hr _ (right_mem_Icc.mpr ht)⟩

theorem Range.critical (h : Range γ ν₀ P G₀) (hγ : VerySoft γ) (hν : 0 < ν₀) :
    3 < P*(3+γ+ν₀) := by
  have ha : 0 < 3+γ+ν₀ := by linarith only [hγ.1,hν]
  exact h.room.trans_le (mul_le_mul_of_nonneg_right (sub_le_self _ h.growth.le) ha.le)

theorem length (b : Angular) (γ P K G₀ : ℝ) (hV : 0 < V₀) :
    duration b γ P K (V₀^G₀) V₀ =
      (HighTail.threshold b/K)/V₀^(timePower γ P G₀) := by
  unfold duration rate timePower
  rw [← Real.rpow_mul hV.le,Real.rpow_add hV,div_div]
  congr 1
  ring

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
