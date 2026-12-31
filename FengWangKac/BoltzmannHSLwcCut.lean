import FengWangKac.BoltzmannHSLwbOrbit
import FengWangKac.BoltzmannHSLwFull
import FengWangKac.BoltzmannHSLvStable

/-! # Truncated shell responses solve the bounded jump equation -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem cutoff_active (he : GoodCut b ε) (γ : ℝ) (hx : ε ≤ speed p) (d : Direction) :
    cutoff b γ ε (p,d) = speed p ^ γ * angleCut b ε (dot (incoming p) d) := by
  have hp := he.range.1.trans_le hx
  rw [cutoff_eq,full_eq hp.ne',angleCut_eq he.positive,truncatedAngle]
  simp only [hx,or_true,and_true,cosine,dot]
  split <;> simp

theorem active_step (he : GoodCut b ε) (hh : 0 < h) (γ : ℝ) (hij : i ≠ j)
    (hf : Continuous F) (hx : ε ≤ speed (extract i j V)) :
    response (finite (angleCut b ε)) h γ i j hf V -
      h * Boltzmann.step (cutoff b γ ε) i j (response (finite (angleCut b ε)) h γ i j hf) V =
    F V := by
  let p := extract i j V
  let t := h * speed p ^ γ
  let f := along i j hf V
  let g := finite (angleCut b ε) t f
  have hp := he.range.1.trans_le hx
  have ht : 0 < t := mul_pos hh (Real.rpow_pos_of_pos hp _)
  have hw := finite_equation he.cutoff ht f (incoming p)
  have ho : f (incoming p) = F V := by
    rw [show f = along i j hf V from rfl,along_apply hij,collide,if_neg hij,
      show p = extract i j V from rfl,outgoing_incoming,replace_extract]
  rw [ho] at hw
  have hu : response (finite (angleCut b ε)) h γ i j hf V = g (incoming p) := by
    rw [response,if_neg hp.ne']
  have hs : Boltzmann.step (cutoff b γ ε) i j
      (response (finite (angleCut b ε)) h γ i j hf) V =
      -(speed p ^ γ * drift (angleCut b ε) g (incoming p)) := by
    rw [Boltzmann.step,drift,← integral_const_mul,← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    dsimp only
    rw [cutoff_active he γ hx,response_collide _ _ _ hij hf hp,hu]
    change (speed p ^ γ * angleCut b ε (dot (incoming p) d)) * (g d - g (incoming p)) =
      -(speed p ^ γ * (angleCut b ε (dot (incoming p) d) * (g (incoming p)-g d)))
    ring
  rw [hu,hs,mul_neg,sub_neg_eq_add,← mul_assoc]
  exact hw

theorem cutoff_step (hb : b.Folded) (hh : 0 < h) (γ : ℝ) (hij : i ≠ j)
    (hf : Continuous F) (ha : Away i j F) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ V,
    response (finite (angleCut b ε)) h γ i j hf V -
      h * Boltzmann.step (cutoff b γ ε) i j (response (finite (angleCut b ε)) h γ i j hf) V =
    F V := by
  obtain ⟨δ,hδ,hz⟩ := ha
  filter_upwards [eventually_good_cut hb,Ioc_mem_nhdsGT hδ] with ε he hε V
  rcases le_or_gt ε (speed (extract i j V)) with hx|hx
  · exact active_step he hh γ hij hf hx
  have hv := hx.trans_le hε.2
  let G := response (finite (angleCut b ε)) h γ i j hf
  have hg (W : Configuration n) (hw : speed (extract i j W) < δ) : G W = 0 :=
    response_zero _ _ _ hij hf fun d => hz _ (by rwa [extract_collide hij,speed_outgoing])
  have hd (d : Direction) : G (collide i j V d) = 0 :=
    hg _ (by rwa [extract_collide hij,speed_outgoing])
  change G V - h * Boltzmann.step _ _ _ G V = F V
  simp only [Boltzmann.step,hg V hv,hz V hv,hd,sub_zero,mul_zero,integral_zero]

theorem response_limit (hb : First b) (hh : 0 < h) (γ : ℝ) (i j : Fin n)
    (hf : Continuous F) (V : Configuration n) :
    Tendsto (fun ε => response (finite (angleCut b ε)) h γ i j hf V)
      (𝓝[>] (0:ℝ)) (𝓝 (response (fullStep b) h γ i j hf V)) := by
  by_cases hx : speed (extract i j V) = 0
  · simp only [response,hx,if_true]
    exact tendsto_const_nhds
  simp only [response,hx,if_false]
  exact fullStep_limit_apply hb
    (mul_pos hh (Real.rpow_pos_of_pos ((speed_nonneg _).lt_of_ne (Ne.symm hx)) _)) _ _

end ParticleFI
end FengWangKac.Boltzmann
