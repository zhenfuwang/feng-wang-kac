import FengWangKac.BoltzmannHighTailTypeII

/-! # Divergence of the normalized duration of high superlevel events -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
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

/-- Times at which some level above the Type I height breaks the
scale-invariant distribution estimate. -/
def bad (u : ℝ → Velocity → ℝ) (T U A p₀ δ : ℝ) :=
  Ioo U T ∩ {s | ∃ M ≥ 1/δ^A⁻¹,
    δ^((3-p₀)/A) < M^p₀*volume.real {v | M < u s v}}

theorem above_three (hγ : VerySoft γ) (hp : 1 < p₀*index γ) : 3 < p₀ := by
  have hθ := (index_mem hγ).1
  apply lt_of_mul_lt_mul_right _ hθ.le
  exact lt_of_le_of_lt (by unfold index; linarith only [hγ.2]) hp

theorem interval (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hc : γ+ν₀ < -2) (hT : 0 < T)
    (h : ¬ LocallyBounded u T) (hp : 1 < p₀*index γ)
    (hU : U < T) (hH : 0 < H) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Ioo (T-H*δ) T ⊆ bad u T U A p₀ δ := by
  let α := (3-p₀)/A
  have hA := P₂.pos
  have hα : α < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (above_three S.soft hp)) hA
  obtain ⟨d,hd,hh⟩ := weak_blowup hl hb P₂ hc hT h hp
    (show 0 < (H^α)⁻¹ by positivity) (H^A⁻¹)
  have he := div_pos (lt_min hd (sub_pos.mpr hU)) hH
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds he)] with δ hδ hδ'
  change 0 < δ at hδ
  obtain ⟨ha,hb'⟩ := lt_min_iff.mp ((lt_div_iff₀' hH).mp hδ')
  intro s hs
  have hs' := sub_pos.mpr hs.2
  have hw : T-s ≤ H*δ := by linarith only [hs.1]
  obtain ⟨M,_,hM,hm⟩ := hh s ⟨by linarith only [hs.1,ha],hs.2⟩
  refine ⟨⟨by linarith only [hs.1,hb'],hs.2⟩,M,le_trans ?_ hM,lt_of_le_of_lt ?_ hm⟩
  · have hi := Real.rpow_le_rpow hs'.le hw (inv_pos.mpr hA).le
    rw [Real.mul_rpow hH.le hδ.le] at hi
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hs' hw hα.le) (by positivity : 0 ≤ (H^α)⁻¹))
  rw [Real.mul_rpow hH.le hδ.le,inv_mul_cancel_left₀ (by positivity : H^α ≠ 0)]

theorem divergence (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hc : γ+ν₀ < -2) (hT : 0 < T)
    (h : ¬ LocallyBounded u T) (hp : 1 < p₀*index γ)
    (hU : U < T) :
    Tendsto (fun δ => volume.real (bad u T U A p₀ δ)/δ) (𝓝[>] 0) atTop := by
  apply Filter.tendsto_atTop.2
  intro B
  let H := |B|+1
  have hH : 0 < H := by unfold H; positivity
  filter_upwards [interval hl hb P₂ hc hT h hp hU hH,self_mem_nhdsWithin] with δ hi hδ
  change 0 < δ at hδ
  have hz := measureReal_mono (μ := volume) hi
    (measure_ne_top_of_subset inter_subset_left measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hz
  exact (le_div_iff₀ hδ).mpr ((mul_le_mul_of_nonneg_right
    ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) hδ.le).trans hz)

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
