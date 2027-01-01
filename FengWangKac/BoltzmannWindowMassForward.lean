import FengWangKac.BoltzmannWindowMassStep

/-! # One threshold for all terminal times at the angular space-time scale -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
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
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

theorem Test.prepare (hp : Params b γ ν₀ l κ j Q R C η δ)
    (hh : 0 < h) (hk : h+κ = 3) (hQ : 1 < Q)
    (hν : 0 < ν₀) (he : H = delay b h ν₀ Q C)
    (ha : ∀ t ≥ (0:ℝ), Ready (u t) γ R)
    (ht : 0 < T) (hs : Test u T κ ν₀ j δ (H*ratio h ν₀)) :
    ∃ U r, Setup b u γ ν₀ l κ j Q R C η δ T H h U (U^(Q-1)) r := by
  obtain ⟨r,hr,hh'⟩ := hs
  have hC := hp.positive
  have hη := hp.level
  have ha' := rad_zero hη hh
  have hv : Tendsto (fun M => (rad η h M)^ν₀) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hν.ne'] using ha'.rpow_const (p := ν₀) (Or.inr hν.le)
  have hi := hv.const_mul (H*ratio h ν₀)
  have hj := hv.const_mul ((r/2)^γ)
  rw [mul_zero] at hi hj
  obtain ⟨U,hU⟩ := eventually_atTop.mp
    ((((eventually_ge_atTop (1:ℝ)).and (ha'.eventually (ge_mem_nhds
      (lt_min hr one_pos)))).and (hi.eventually (ge_mem_nhds ht))).and
      (hj.eventually (ge_mem_nhds hC)))
  refine ⟨U,r,hp,hh,hk,hQ,hν,he,((hU U le_rfl).1.1.1),le_rfl,hr,ha,hh',?_,
    fun M hM => (hU M hM).1.1.2,?_⟩
  · intro M hM
    obtain ⟨⟨h, _⟩,hs'⟩ := (hU M hM).1
    rw [edge,twice hη (one_pos.trans_le h),← mul_assoc]
    exact sub_nonneg.mpr hs'
  intro M hM
  have hj' := rad_pos hη (one_pos.trans_le (hU M hM).1.1.1) h
  rw [Real.rpow_neg hj'.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (hU M hM).2

theorem forward (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ H > (0:ℝ), ∃ δ > (0:ℝ), ∀ T > (0:ℝ),
      Test u T (-γ-ν₀) ν₀ (3/ν₀) δ H → LocallyBounded u T := by
  let κ := -γ-ν₀
  let h := 3+γ+ν₀
  have hn := hb.exponent.1
  have hν : ν₀ < 1 := by linarith only [hc,S.soft.1]
  have hh : 0 < h := by unfold h; linarith only [S.soft.1,hn]
  let Q := 3/h+1
  have hQ : 1 < Q := lt_add_of_pos_left _ (by positivity)
  obtain ⟨R,hR,ha⟩ := CriticalTail.ready hl
  obtain ⟨C,η,δ,hp⟩ := parameters hb hν (show γ+κ = -ν₀ by unfold κ; ring) hR Q
  let H := delay b h ν₀ Q C
  have hH := delay_pos b hh hn hp.positive Q
  refine ⟨H * ratio h ν₀,mul_pos hH (one_pos.trans (ratio_gt hh hn)),δ,hp.small,?_⟩
  intro T ht hs
  obtain ⟨U,r,hz⟩ := Test.prepare hp hh (by unfold h κ; ring) hQ hn rfl ha ht hs
  refine (hz.terminal hl hb ht).regular hl hb hc ht (one_pos.trans hQ) ?_
  change 3 < (3/h+1)*h
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul]
  linarith

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
