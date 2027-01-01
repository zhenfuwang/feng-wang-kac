import FengWangKac.BoltzmannCriticalWindowEndpoint

/-! # Selecting a uniform threshold at any prescribed critical window length -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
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
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}

/-- It suffices to test one velocity cutoff at each level on a sequence of starting scales. -/
def Route (X₀ : ℝ → ℝ) (u : ℝ → Velocity → ℝ) (T P e c W₀ Q δ A : ℝ) : Prop :=
  ∃ᶠ U : ℝ in atTop, ∀ M ≥ U, test u (T-c/M^e) T P e W₀ A M
    (speed δ (X₀ U*M^(P-Q)) W₀)

def Along (u : ℝ → Velocity → ℝ) (T P e c W₀ Q δ A : ℝ) : Prop :=
  ∃ᶠ U : ℝ in atTop, ∀ M ≥ U, test u (T-c/M^e) T P e W₀ A M
    (speed δ (U^(Q-1)*M^(P-Q)) W₀)

theorem shrinking (hT : 0 < T) (he : 0 < e) (c : ℝ) :
    ∀ᶠ M : ℝ in atTop, c/M^e < T := by
  have ht := (tendsto_rpow_neg_atTop he).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hT),eventually_gt_atTop 0] with M hm hM
  rwa [Real.rpow_neg hM.le,← div_eq_mul_inv] at hm

theorem flexible (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hc' : 0 < c)
    (hQ : P < Q) (hq : 0 < BalanceTail.exponent γ Q)
    (X₀ : ℝ → ℝ) (hx₀ : ∀ U ≥ (1:ℝ), 1 ≤ X₀ U ∧
      ∀ t ≥ 0, ∀ M ∈ Ioc (0:ℝ) U, tail M (u t) ≤ X₀ U*M^(1-Q)) :
    ∃ δ > (0:ℝ), ∃ A > (0:ℝ), ∀ T > (0:ℝ),
      Route X₀ u T P (P*ν₀/3) c (3/ν₀) Q δ A → LocallyBounded u T := by
  have hν := hb.exponent.1
  let e := P*ν₀/3
  have hp : 0 < e := by unfold e; positivity
  have hw : 0 < 3/ν₀ := by positivity
  have hi : 1/(3/ν₀) = ν₀/3 := by field_simp
  have hh : 0 < c/2^e := by positivity
  have hz : 3 ≤ Q := by linarith only [he,mul_lt_mul_of_pos_left hc hP,hQ]
  obtain ⟨K,hk,hk'⟩ := select b hp hh hq (Fisher.information f)
  obtain ⟨R,hR,hr⟩ := ready hl
  obtain ⟨L,δ,hd⟩ := CriticalTail.choose b R (8*K) Q ν₀ hb.lower_pos hw
  have hδ := hd.positive
  refine ⟨δ,hδ,limit b K Q δ,limit_pos b hk.positive Q hδ,fun T ht h => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp (shrinking ht hp c)
  obtain ⟨U,hu,h₀,h₁⟩ := (h.and_eventually
    ((eventually_ge_atTop 1).and (eventually_ge_atTop m))).exists
  have h₂ := exponent_eq he
  have hx : Setup b u γ ν₀ l T R K P Q L δ (c/2^e) U (X₀ U) (3/ν₀)
      (Fisher.information f) := by
    refine ⟨hP,he,hz,h₂.symm ▸ hp,hw,hi,hk,hd,hh,hk',h₀,(hx₀ U h₀).1,(hx₀ U h₀).2,hr,?_,?_⟩
    · intro M hM
      rw [edge_eq (one_pos.trans_le (h₀.trans hM)) h₂.symm]
      exact sub_nonneg.mpr (hm M (h₁.trans hM)).le
    intro M hM
    rw [edge_eq (one_pos.trans_le (h₀.trans hM)) h₂.symm]
    exact hu M hM
  exact hx.regular hl hb hc ht hQ

theorem selection (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hc' : 0 < c)
    (hQ : P < Q) (hq : 0 < BalanceTail.exponent γ Q) :
    ∃ δ > (0:ℝ), ∃ A > (0:ℝ), ∀ T > (0:ℝ),
      Along u T P (P*ν₀/3) c (3/ν₀) Q δ A → LocallyBounded u T := by
  apply flexible hl hb hc hP he hc' hQ hq (fun U => U^(Q-1))
  intro U hU
  have hz : 3 ≤ Q := by linarith only [he,mul_lt_mul_of_pos_left hc hP,hQ]
  have hn : 0 ≤ Q-1 := by linarith
  refine ⟨Real.one_le_rpow hU hn,fun t ht M hm => ?_⟩
  have hp := hm.1
  refine (tail_le_one (hl.density _ ht) hp).trans ?_
  rw [show 1-Q = -(Q-1) by ring,Real.rpow_neg hp.le,← div_eq_mul_inv,
    one_le_div (by positivity)]
  exact Real.rpow_le_rpow hp.le hm.2 hn

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
