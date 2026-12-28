import FengWangKac.LandauStageBernstein

/-! # A linear growth estimate on the logarithmic gradient up to the horizon -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

theorem Flow.gradient (hsol : Flow S u σ) (hi : Admissible a (u 0))
    (hgrad : ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hl : 0 < d) (hL : 0 < L) (hp : ∀ t, 0 ≤ t → GaussianProfile d L (u t)) :
    ∃ G > 0, ∀ t, 0 ≤ t → t ≤ S → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v := by
  obtain ⟨U,C,hC,c,hc,hg⟩ := bernstein_gaussian_estimates hl hL
  have hY (t) (ht : 0 ≤ t) := hg _ (hp t ht) (hsol.slice _ ht)
  have hy t (ht : 0 ≤ t) v := zero_lt_one.trans_le ((hY t ht).one_le v)
  have hψ := smooth_bernsteinPsi hsol.smooth (fun t ht => hsol.pos t ht.le)
    (fun t ht => hy t ht.le)
  have hcont := continuousOn_bernsteinPsi hsol.continuous hsol.pos hgrad hy
  have hsp (t) (ht : 0 < t) : ContDiff ℝ (1+1) (bernsteinPsi U (u t)) :=
    c2 (smooth_space hψ ht)
  have htime (t) (ht : 0 < t) (v : Velocity) :
      DifferentiableAt ℝ (fun s => bernsteinPsi U (u s) v) t := by
    have hd : DifferentiableAt ℝ (fun s : ℝ => (s,v)) t := by fun_prop
    exact ((smooth_at hψ ht v).differentiableAt (by simp)).comp t hd
  obtain ⟨D,hD,hcut⟩ := exists_bernsteinCutoff hC hC
  let K := max (a.L₁ ^ 2 / c) (max (1 * (4*C^2 + 4*C)) (4*D/c))
  have hK : 0 < K := lt_of_lt_of_le (show 0 < 4 * D / c by positivity)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨√C * √K, by positivity, ?_⟩
  intro T hT hTS v
  obtain ⟨χ,hs,hk,hr,hv,he⟩ := hcut v
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hpsi : χ v * bernsteinPsi U (u T) v ≤ K := by
    refine bernstein_localized_maximum (χ := fun _ => χ)
      (Ψ := fun t => bernsteinPsi U (u t)) (p := fun t => logGradient (u t))
      (Y := fun t => bernsteinY U (u t)) (σ := σ) (C := C) hc
      (by positivity : 0 ≤ a.L₁ ^ 2 / c) hT
      ((hs.continuous.comp continuous_snd).continuousOn.mul hcont)
      (fun t ht => ⟨hs, hsp t ht⟩) (fun t ht w => ⟨differentiableAt_const _, htime t ht w⟩)
      ⟨R, ?_⟩ ?_ (fun _ _ => hr) (fun t ht w => (hY t ht.1.le).one_le w)
      ?_ (fun t ht => hsol.bernstein_inequality ht.1 (ht.2.trans hTS) (hY t ht.1.le)) ?_ v
    · intro _ _ w hw
      by_contra hn
      have hm := hR (subset_tsupport χ (show w ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hw.not_ge hm
    · intro w
      refine (mul_le_mul_of_nonneg_left ((hY 0 le_rfl).psi_le_of_gradient hc w
        (hi.gradient_bound w)) (hr w).1).trans ?_
      exact mul_le_of_le_one_left (by positivity) (hr w).2
    · intro t ht w
      exact (hY t ht.1.le).elliptic w _ (hsol.factor t ht.1 w)
    · intro t ht w hw
      have hy := hY t ht.1.le
      obtain ⟨_,h1,h2⟩ := hy.frame w _ (hsol.factor t ht.1 w)
      simpa [bernsteinError] using he w (σ t w) (bernsteinY U (u t) w) hw h1 h2 (hy.upper w)
  rw [hv, one_mul] at hpsi
  exact (hY T hT).gradient_le_of_psi hC v hpsi

namespace Run
variable (W : Run Z S)

theorem diagonal (t : ℝ) (ht : 0 < t) (i : Fin 3) (x : Velocity) :
    |secondPartial (W.u t) i i x| ≤ Z.K := by
  obtain ⟨s,hs,he⟩ := W.positive t ht
  rw [he]
  exact (Z.second (Ioo_subset_Ioc_self hs) [i,i] le_rfl x).trans
    (mul_le_of_le_one_right Z.uniform.size.le (weight_one _ _))

theorem gradient_continuous :
    ContinuousOn (fun z : ℝ × Velocity => gradient (W.u z.1) z.2) (Ici 0 ×ˢ univ) :=
  W.flow.gradient_continuous W.diagonal W.density

theorem score_continuous :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (W.u z.1) z.2) (Ici 0 ×ˢ univ) :=
  W.flow.score_continuous W.diagonal W.density

theorem gradient :
    ∃ G > 0, ∀ t, 0 ≤ t → t ≤ S → ∀ v, ‖logGradient (W.u t) v‖ ≤ G * bracket v := by
  obtain ⟨_,hl,_,hL,hp⟩ := W.profile
  exact W.flow.gradient W.density W.score_continuous hl hL hp

end Run

end Stage

end Landau

end FengWangKac
