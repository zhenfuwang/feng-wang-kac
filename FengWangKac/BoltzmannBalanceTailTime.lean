import FengWangKac.BoltzmannBalanceTailWitness

/-! # Time distribution of large superlevel sets at intermediate exponents -/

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

def eventsAt (u : ℝ → Velocity → ℝ) (U T P Q H : ℝ) :=
  Ioo U T ∩ {s | ∃ M ≥ (1:ℝ), H^(Q/(P-3)) < M ∧
    H^Q < M^P*volume.real {v | M < u s v}}

def Test (u : ℝ → Velocity → ℝ) (T P Q : ℝ) : Prop :=
  ∃ U ∈ Ico (0:ℝ) T, ∃ B : ℝ, ∃ᶠ H : ℝ in atTop,
    H*volume.real (eventsAt u U T P Q H) ≤ B

theorem duration_limit (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 3 < P) (hp : 0 ≤ exponent γ P)
    (hq : 0 < Q) (hu : Q*ν₀ < P*(3+γ+ν₀)-3) (hT : 0 < T) (hs : ¬ LocallyBounded u T)
    (hU : U < T) :
    Tendsto (fun H => H*volume.real (eventsAt u U T P Q H)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro B
  let L := |B|+1
  have hL : 0 < L := by unfold L; positivity
  have ht : Tendsto (fun H : ℝ => L/H) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [witness hl hb hc hP hp hq hu hT hs 1 hL one_pos,eventually_gt_atTop 0,
    ht.eventually (gt_mem_nhds (sub_pos.mpr hU))] with H hh hH hu'
  have hi : Ioo (T-L/H) T ⊆ eventsAt u U T P Q H := by
    intro s h
    obtain ⟨M,hM,ha,hb⟩ := hh s h
    rw [one_mul] at ha hb
    exact ⟨⟨by linarith only [hu',h.1],h.2⟩,M,hM,ha,hb⟩
  have hz := measureReal_mono (μ := volume) hi
    (measure_ne_top_of_subset inter_subset_left measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hz
  exact ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)).trans
    ((div_le_iff₀' hH).mp hz)

theorem of_local (ht : 0 < T) (h : LocallyBounded u T) (hP : 3 < P) (hq : 0 < Q) :
    Test u T P Q := by
  obtain ⟨d,hd,R,_,hr⟩ := h
  let U := max 0 (T-d)
  have hu : U ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩
  refine ⟨U,hu,0,Eventually.frequently ?_⟩
  filter_upwards [(tendsto_rpow_atTop (div_pos hq (sub_pos.mpr hP))).eventually
    (eventually_ge_atTop R),eventually_gt_atTop 0] with H hh hH
  have hz : eventsAt u U T P Q H = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro s ⟨hs,M,_,hM,he⟩
    have hv := hr s (by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith only [hs.1,show T-d ≤ U from le_max_right _ _],
        by linarith only [hs.2,hd]⟩)
    have hi : volume {v | M < u s v} = 0 := by
      have hy := hv.mono (fun _ hy => not_lt.mpr (hy.trans (hh.trans hM.le)))
      simpa only [not_not] using ae_iff.mp hy
    rw [Measure.real,hi,ENNReal.toReal_zero,mul_zero] at he
    exact (Real.rpow_nonneg hH.le _).not_gt he
  simp [hz]

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
