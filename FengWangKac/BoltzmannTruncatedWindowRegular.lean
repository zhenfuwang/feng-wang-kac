import FengWangKac.BoltzmannTruncatedWindowLower

/-! # A bounded mixed weak norm near every regular time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TruncatedWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial hiding frequency
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}
variable {g₂ : ℕ → ℕ} {m₂ : ℕ}
open FrequentWindow
variable {Z₂ : ℝ → ℝ} {q₂ : ℝ}

def Small (u : ℝ → Velocity → ℝ) (T p₁ q₁ w₀ ε : ℝ) :=
  ∃ U ∈ Ico (0:ℝ) T, ∃ Z₂, Envelope u U T p₁ q₁ w₀ Z₂ ∧
    ∃ᶠ n : ℕ in atTop, action Z₂ U T n ≤ ε*n

theorem small (hl : S.Limit φ u) (ht : 0 < T) (h : LocallyBounded u T)
    (hp : 0 < p₁) (hq : 0 < q₁) (he : 0 < ε) (w₀ : ℝ) :
    Small u T p₁ q₁ w₀ ε := by
  obtain ⟨d,hd,L,hL,hm⟩ := h
  let U := max 0 (T-d)
  have hu : U ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (w₀/p₁*(p₁+1)))
  obtain ⟨hn',hn''⟩ := max_lt_iff.mp hn
  obtain ⟨Y,hY,hh⟩ := hl.moment n (by exact_mod_cast hn')
  let Z := (L^p₁*Y)^q₁⁻¹
  have hz : 0 < Z := by unfold Z; positivity
  refine ⟨U,hu,fun _ => Z,⟨measurable_const,fun _ => hz.le,?_⟩,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    intro M hM
    have hv := hm s (by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith only [hs.1,show T-d ≤ U from le_max_right _ _],
        by linarith only [hs.2,hd]⟩)
    unfold Z
    rw [Real.rpow_inv_rpow (by positivity) hq.ne']
    have h₃ := one_pos.trans_le hM
    exact (tail_price (hl.density _ (hu.1.trans hs.1.le)) hv hL h₃ hp hn''.le
      (hh s (hu.1.trans hs.1.le))).trans (div_le_self (by positivity) hM)
  apply Eventually.frequently
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((T-U)*Z/ε))] with i hi
  have h₁ : action (fun _ => Z) U T i ≤ ∫ _ in Ioc U T, Z :=
    integral_mono (integrable_const _) (integrable_const _) (fun _ => min_le_left _ _)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hu.2.le] at h₁
  exact h₁.trans (((div_le_iff₀ he).mp hi).trans_eq (mul_comm _ _))

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hq₁ : 0 < q₁) (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1) :
    ∃ ε > (0:ℝ), ∀ T > (0:ℝ),
      Small u T p₁ q₁ (MixedWindow.weight γ P q₁) ε ↔ LocallyBounded u T := by
  obtain ⟨ε,hε,hh⟩ := lower hl hb hc hP he hq₁ hp hscale hstop
  refine ⟨ε,hε,fun T ht => ⟨?_,fun h => small hl ht h (by linarith only [hp]) hq₁ hε _⟩⟩
  rintro ⟨U,hu,Z₂,hz,h⟩
  by_contra hs
  obtain ⟨n,h₁,h₂⟩ := (h.and_eventually (hh T ht hs U hu.2)).exists
  exact (h₂ Z₂ hz).not_ge h₁

end TruncatedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
