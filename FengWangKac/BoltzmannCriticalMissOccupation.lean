import FengWangKac.BoltzmannCriticalMissPulse

/-! # An endpoint lower bound for the duration at a single density level -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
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
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

/-- Duration above relative height X inside the tested terminal interval. -/
def occupation (u : ℝ → Velocity → ℝ) (T P e D M X : ℝ) :=
  volume.real {t ∈ Ioc (T-D/M^e) T | X*M^(1-P) < tail M (u t)}

theorem Pulse.duration (h : Pulse u T P e θ c H M X) (hM : 0 < M) (hX : 0 < X)
    (hc : 0 < c) (hD : H+c < X^θ*D) :
    c ≤ X^θ*M^e*occupation u T P e D M X := by
  obtain ⟨t,ht,_,h⟩ := h
  have hr : 0 < X^θ*M^e := by positivity
  have h₁ : (H+c)/(X^θ*M^e) < D/M^e := by
    rw [div_mul_eq_div_div,div_lt_div_iff_of_pos_right (by positivity)]
    exact (div_lt_iff₀' (by positivity)).mpr hD
  rw [add_div] at h₁
  have h₂ : Icc (t-c/(X^θ*M^e)) t ⊆
      {s ∈ Ioc (T-D/M^e) T | X*M^(1-P) < tail M (u s)} :=
    fun s hs => ⟨⟨by linarith only [hs.1,ht.1,h₁],hs.2.trans ht.2.le⟩,h s hs⟩
  have h₃ := measureReal_mono (μ := volume) h₂
    (measure_ne_top_of_subset (fun _ h => h.1) measure_Ioc_lt_top.ne)
  rw [Real.volume_real_Icc_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at h₃
  exact (div_le_iff₀' hr).mp h₃

theorem heights (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3) :
    ∃ c > (0:ℝ), ∀ T > (0:ℝ), ¬ LocallyBounded u T →
    ∀ H > (0:ℝ), ∀ N : ℝ, ∀ᶠ X : ℝ in atTop, ∃ M ≥ N, 0 < M ∧
      c ≤ X^(index γ)*M^(P*ν₀/3)*occupation u T P (P*ν₀/3) H M X := by
  have hv := hb.exponent.1
  have hp' : 0 < P := by linarith
  have ha : 0 < BalanceTail.exponent γ P := by rw [CriticalWindow.exponent_eq he]; positivity
  obtain ⟨K,hk⟩ := BalanceTail.prices γ P (Fisher.information f) ha
  let c := length b γ P K 1/2
  have hc' : 0 < c := half_pos (length_pos b ha hk.positive one_pos)
  refine ⟨c,hc',?_⟩
  intro T ht hs H hH N
  have hh := pulses hl hb hc ht hs hp he ha hk N
  rw [CriticalWindow.exponent_eq he] at hh
  filter_upwards [hh,eventually_gt_atTop 0,
    (tendsto_rpow_atTop (index_mem S.soft).1).eventually
      (eventually_gt_atTop ((1/2+c)/H))] with X h hX hz
  obtain ⟨M,hM,hM',h₁⟩ := h
  exact ⟨M,hM,hM',h₁.duration hM' hX hc' ((div_lt_iff₀ hH).mp hz)⟩

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
