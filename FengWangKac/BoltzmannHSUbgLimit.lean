import FengWangKac.BoltzmannHSUbgSlope

/-! # Passing the far collision arc to a density limit with bounded information -/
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

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

def rimBend (ρ : ℝ) (f : Velocity → ℝ) (w : Velocity) (s : ℝ) (X : Spin) :=
  rim ρ |X.1| (bend f w s X)

theorem rimBend_meas (hf : Measurable f) (w : Velocity) (ρ s : ℝ) :
    Measurable (rimBend ρ f w s) :=
  rim_meas _ measurable_fst.abs (bend_meas hf w s)

theorem rimBend_bound (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hρ : 0 < ρ) (hs : FoldAngle s)
    (hi : Expected (spinLaw γ) (rimSlope (ρ/2) f w) B) :
    Expected (spinLaw γ) (rimBend ρ f w s) (4*B*s) := by
  let G := fun z : ℝ × Spin => rim ρ |z.2.1|
    (Temporal.slope f (partner w z.2 - kick z.1 z.2) * |z.2.1|)
  have hm : Measurable G :=
    rim_meas _ measurable_snd.fst.abs (((slope_continuous hf).measurable.comp
      ((continuous_partner continuous_const continuous_snd).sub
        (continuous_kick continuous_fst continuous_snd)).measurable).mul measurable_snd.fst.abs)
  have hn (z : ℝ × Spin) : 0 ≤ G z :=
    rim_nn _ _ (mul_nonneg (slope_nonneg _ _) (abs_nonneg _))
  have hh := Fisher.Temporal.interval (s := 0) (t := s) hm hn
    (ν := spinLaw γ) (K := 4*B) (fun r hr => rimSlope_post hf hγ hρ hi (by
      rw [uIcc_of_le hs.1.le] at hr
      exact ⟨hr.1,hr.2.trans hs.2⟩))
  rw [zero_sub,abs_neg,abs_of_pos hs.1] at hh
  refine hh.mono (rimBend_meas hf.continuous.measurable _ _ _)
    (fun _ => rim_nn _ _ (abs_nonneg _)) (fun X => ?_)
  by_cases h : ρ ≤ |X.1|
  · simpa only [rimBend,G,rim,if_pos h] using bend_arc (LongTime.slice_c1 hf) w s X
  rw [rimBend,rim,if_neg h]
  exact integral_nonneg fun _ => hn _

theorem rimBend_compare (hf : Density f) (hg : Density g) (hγ : VerySoft γ)
    (hρ : 0 < ρ) (hs : FoldAngle s) (hi : Expected (spinLaw γ) (rimBend ρ f w s) B) :
    Expected (spinLaw γ) (rimBend ρ g w s)
      (B+(2*((ρ/2)^γ*velocityL1 f g)+ρ^γ*velocityL1 f g)) := by
  have hm := (hf.measurable.sub hg.measurable).abs
  have hd := density_difference hf hg
  have h₁ := rim_post hm (fun _ => abs_nonneg _) hd w hγ hρ hs
  have h₂ := rim_partner hm (fun _ => abs_nonneg _) hd w hγ.nonpos hρ
  refine (hi.add (h₁.add h₂)).mono (rimBend_meas hg.measurable _ _ _)
    (fun _ => rim_nn _ _ (abs_nonneg _)) (fun X => ?_)
  simp only [rimBend,bend,rim]
  split
  · let x := partner w X - kick s X
    let y := partner w X
    linarith only [abs_sub_le (g x) (f x) (g y),abs_sub_le (f x) (f y) (g y),
      abs_sub_comm (f x) (g x)]
  simp

theorem rimBend_limit (H : S.Limit φ u) (ht : 0 ≤ t)
    (hp : Expected volume (rimPower (2*γ+2) (ρ/2) (u t) w) B)
    (hρ : 0 < ρ) (hs : FoldAngle s) (hΛ : 0 < Λ) :
    Expected (spinLaw γ) (rimBend ρ (u t) w s)
      (4*(Λ*Fisher.information f+Λ⁻¹*B)*s) := by
  let Z := fun ε : ℝ => 4*(Λ*Fisher.information f + Λ⁻¹*(B+(ρ/2)^(2*γ+2)*ε))*s +
    (2*((ρ/2)^γ*ε)+ρ^γ*ε)
  have hh (n : ℕ) : Expected (spinLaw γ) (rimBend ρ (u t) w s)
      (Z (velocityL1 (S.path (φ n) t) (u t))) := by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
    have hd := S.densities (φ n) ht
    have hj := rimPower_compare (H.density _ ht) hd hp
      (show 2*γ+2 ≤ 0 by linarith [S.soft.2]) (half_pos hρ)
    have hi := rimSlope_pre hf (S.information _ ht) hj (half_pos hρ) hΛ
    exact rimBend_compare hd (H.density _ ht) S.soft hρ hs
      (rimBend_bound hf S.soft hρ hs hi)
  have hc : Continuous Z := by unfold Z; fun_prop
  have h₀ : Z 0 = 4*(Λ*Fisher.information f+Λ⁻¹*B)*s := by simp [Z]
  rw [← h₀]
  exact ⟨(hh 0).integrable,ge_of_tendsto' ((hc.tendsto _).comp (H.strong _ ht))
    fun n => (hh n).le⟩

theorem bend_split (H : S.Limit φ u) (ht : 0 ≤ t)
    (hp : Expected volume (potential q (u t) w) B)
    (hq : q ≤ γ) (hq' : 2*γ+2 ≤ q)
    (hρ : 0 < ρ) (hs : FoldAngle s) (hΛ : 0 < Λ) :
    Expected (spinLaw γ) (bend (u t) w s)
      (3*(ρ^(γ-q)*B)+4*(Λ*Fisher.information f+Λ⁻¹*((ρ/2)^(2*γ+2-q)*B))*s) := by
  have hf := H.density _ ht
  have hn := innerCut_partner hf.measurable hf.nonneg hp hq (show γ < 0 by linarith [S.soft.2]) hρ
  have hj := innerCut_post hf.measurable hf.nonneg hp hq S.soft hρ hs
  have hi := rimBend_limit H ht (rimPower_pre hf hp hq' (half_pos hρ)) hρ hs hΛ
  refine (((hj.add hn).add hi).mono (bend_meas hf.measurable w s)
    (fun _ => abs_nonneg _) (fun X => ?_)).trans (le_of_eq (by ring))
  by_cases hh : |X.1| ≤ ρ
  · simp only [innerCut,if_pos hh]
    refine le_add_of_le_of_nonneg ?_ (rim_nn _ _ (abs_nonneg _))
    rw [bend]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hf.nonneg _),abs_of_nonneg (hf.nonneg _)])
  simp only [innerCut,if_neg hh,rimBend,rim,if_pos (le_of_not_ge hh),zero_add,le_refl]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
