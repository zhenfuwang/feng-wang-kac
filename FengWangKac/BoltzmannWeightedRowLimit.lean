import FengWangKac.BoltzmannWeightedRowSlope

/-! # A weighted angular split for rough viscosity limits -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

namespace WeightedRow
open Fisher.LocalCap
variable {ι : ℝ}

theorem far (H : S.Limit φ u) (ht : 0 ≤ t) (hu : ι ≤ 1)
    (hi : ∃ᶠ n in atTop, Expected volume
      (Nested.Endpoint.Polynomial.potential 0 (FisherAt (S.path (φ n) t)) w ι) I)
    (hp : Expected volume (rimPower (2*γ+2+ι) (ρ/2) (u t) w) B)
    (hρ : 0 < ρ) (hs : FoldAngle s) (hΛ : 0 < Λ) :
    Expected (spinLaw γ) (rimBend ρ (u t) w s)
      (4*(Λ*I+Λ⁻¹*B)*s) := by
  let Z := fun ε : ℝ => 4*(Λ*I + Λ⁻¹*(B+(ρ/2)^(2*γ+2+ι)*ε))*s +
    (2*((ρ/2)^γ*ε)+ρ^γ*ε)
  have hh : ∃ᶠ n in atTop, Expected (spinLaw γ) (rimBend ρ (u t) w s)
      (Z (velocityL1 (S.path (φ n) t) (u t))) := by
    refine hi.mono fun n hn => ?_
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
    have hd := S.densities (φ n) ht
    have hj := rimPower_compare (H.density _ ht) hd hp
      (show 2*γ+2+ι ≤ 0 by linarith [S.soft.2]) (half_pos hρ)
    have hi := slope_bound hf hn hj (half_pos hρ) hΛ
    exact rimBend_compare hd (H.density _ ht) S.soft hρ hs
      (rimBend_bound hf S.soft hρ hs hi)
  have hc : Continuous Z := by unfold Z; fun_prop
  have h₀ : Z 0 = 4*(Λ*I+Λ⁻¹*B)*s := by simp [Z]
  rw [← h₀]
  obtain ⟨_,h₁⟩ := hh.exists
  refine ⟨h₁.integrable,?_⟩
  by_contra! he
  obtain ⟨_,hh',ht'⟩ := (hh.and_eventually
    (((hc.tendsto _).comp (H.strong _ ht)).eventually (gt_mem_nhds he))).exists
  exact ht'.not_ge hh'.le

theorem split (H : S.Limit φ u) (ht : 0 ≤ t) (hu : ι ≤ 1)
    (hi : ∃ᶠ n in atTop, Expected volume
      (Nested.Endpoint.Polynomial.potential 0 (FisherAt (S.path (φ n) t)) w ι) I)
    (hp : Expected volume (potential q (u t) w) B)
    (hq : q ≤ γ) (hq' : 2*γ+2+ι ≤ q)
    (hρ : 0 < ρ) (hs : FoldAngle s) (hΛ : 0 < Λ) :
    Expected (spinLaw γ) (bend (u t) w s)
      (3*(ρ^(γ-q)*B)+4*(Λ*I+Λ⁻¹*((ρ/2)^(2*γ+2+ι-q)*B))*s) := by
  have hf := H.density _ ht
  have hn := innerCut_partner hf.measurable hf.nonneg hp hq (show γ < 0 by linarith [S.soft.2]) hρ
  have hj := innerCut_post hf.measurable hf.nonneg hp hq S.soft hρ hs
  have hi := far H ht hu hi (rimPower_pre hf hp hq' (half_pos hρ)) hρ hs hΛ
  refine (((hj.add hn).add hi).mono (bend_meas hf.measurable w s)
    (fun _ => abs_nonneg _) (fun X => ?_)).trans (le_of_eq (by ring))
  by_cases hh : |X.1| ≤ ρ
  · simp only [innerCut,if_pos hh]
    refine le_add_of_le_of_nonneg ?_ (rim_nn _ _ (abs_nonneg _))
    rw [bend]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hf.nonneg _),abs_of_nonneg (hf.nonneg _)])
  simp only [innerCut,if_neg hh,rimBend,rim,if_pos (le_of_not_ge hh),zero_add,le_refl]

end WeightedRow
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
