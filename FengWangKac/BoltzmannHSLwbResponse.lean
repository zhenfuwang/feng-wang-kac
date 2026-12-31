import FengWangKac.BoltzmannHSLwbChart

/-! # Angular evolution on a pair of particle labels -/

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

def along (i j : Fin n) (hf : Continuous F) (V : Configuration n) :=
  sectionOf i j hf V (center (extract i j V)) (speed (extract i j V))

theorem along_apply (hij : i ≠ j) (hf : Continuous F) (V : Configuration n) (e : Direction) :
    along i j hf V e = F (collide i j V e) := by
  rw [collide,if_neg hij]
  rfl

/-- The one-pair implicit step is defined on the complement of the pair diagonal
and extended by zero there. It is used on inputs vanishing on a neighborhood
of that diagonal. -/
def response (P : ℝ → SphereOperator) (h γ : ℝ) (i j : Fin n)
    (hf : Continuous F) (V : Configuration n) : ℝ :=
  if speed (extract i j V) = 0 then 0 else
    P (h * speed (extract i j V) ^ γ) (along i j hf V) (incoming (extract i j V))

theorem response_nonneg (hP : Resolvent P) (hh : 0 < h) (γ : ℝ) (i j : Fin n)
    (hf : Continuous F) (hn : ∀ V, 0 ≤ F V) (V : Configuration n) :
    0 ≤ response P h γ i j hf V := by
  rw [response]
  split
  · exact le_rfl
  next hs =>
    have ht := mul_pos hh (Real.rpow_pos_of_pos ((speed_nonneg _).lt_of_ne (Ne.symm hs)) γ)
    exact hP.positivity ht _ (fun _ => hn _) _

theorem response_zero (P : ℝ → SphereOperator) (h γ : ℝ) (hij : i ≠ j) (hf : Continuous F)
    (hz : ∀ d, F (collide i j V d) = 0) : response P h γ i j hf V = 0 := by
  have h₀ : along i j hf V = 0 :=
    ContinuousMap.ext fun d => (along_apply hij _ _ _).trans (hz d)
  simp [response,h₀]

/-- Vanishing on some fixed open tube around the pair diagonal. -/
def Away (i j : Fin n) (F : Configuration n → ℝ) : Prop :=
  ∃ δ > 0, ∀ V, speed (extract i j V) < δ → F V = 0

theorem Away.response (ha : Away i j F) (hij : i ≠ j) (P : ℝ → SphereOperator)
    (h γ : ℝ) (hf : Continuous F) : Away i j (response P h γ i j hf) := by
  obtain ⟨δ,hδ,hz⟩ := ha
  refine ⟨δ,hδ,fun V hv => response_zero P h γ hij hf fun d => hz _ ?_⟩
  rwa [extract_collide hij,speed_outgoing]

theorem extract_smooth (i j : Fin n) : ContDiff ℝ ∞ (extract i j) := by
  unfold extract
  fun_prop

theorem response_regular (hP : Resolvent P) (hh : 0 < h) (γ : ℝ)
    (hf : ContDiff ℝ 2 F) (hx : speed (extract i j V) ≠ 0) :
    ContDiffAt ℝ 2 (response P h γ i j hf.continuous) V := by
  let p := extract i j
  let e := incoming (p V)
  let t X := h * speed (p X) ^ γ
  let q : Configuration n → Parameters n :=
    fun X => (X, center (p X), speed (p X), chart e (p X))
  have hp : ContDiffAt ℝ ∞ p V := (extract_smooth i j).contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun X => center (p X)) V :=
    contDiffAt_const.smul (hp.fst.add hp.snd)
  have hr := speed_smooth hp hx
  have hq : ContDiffAt ℝ ∞ q V :=
    contDiffAt_id.prodMk (hc.prodMk (hr.prodMk (chart_smooth hp hx)))
  have ht : ContDiffAt ℝ ∞ t V :=
    contDiffAt_const.mul (hr.rpow_const_of_ne hx)
  have hn : 0 < t V := mul_pos hh (Real.rpow_pos_of_pos
    ((speed_nonneg _).lt_of_ne hx.symm) γ)
  have hm : (2:WithTop ℕ∞) ≤ (⊤:ℕ∞) := WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)
  have h₁ : ContDiffAt ℝ 2 (fun X => P (t X)) V :=
    ((hP.smooth hn).comp V ht).of_le hm
  have h₂ : ContDiffAt ℝ 2 (fun X => sample i j hf.continuous (q X)) V :=
    (sample_smooth i j hf).contDiffAt.comp V (hq.of_le hm)
  have ev : ContDiff ℝ 2 (ContinuousMap.evalCLM ℝ (M := ℝ) e) := ContinuousLinearMap.contDiff _
  refine (ev.contDiffAt.comp V (h₁.clm_apply h₂)).congr_of_eventuallyEq ?_
  have hne : ContinuousAt (fun X => speed (e,-(incoming (p X):Velocity))) V :=
    continuous_speed.continuousAt.comp
      (continuousAt_const.prodMk_nhds (direction_smooth hp hx).continuousAt.neg)
  filter_upwards [hr.continuousAt.eventually_ne hx,
    hne.eventually_ne (chart_regular (p V)),ht.continuousAt.eventually (lt_mem_nhds hn)]
    with X hX hX' hX''
  rw [response,if_neg hX]
  exact chart_response hP hX'' _ _ _ _ _ _ hX'

theorem response_smooth (hP : Resolvent P) (hh : 0 < h) (γ : ℝ) (hij : i ≠ j)
    (hf : ContDiff ℝ 2 F) (ha : Away i j F) :
    ContDiff ℝ 2 (response P h γ i j hf.continuous) := by
  rw [contDiff_iff_contDiffAt]
  intro V
  by_cases hx : speed (extract i j V) = 0
  · obtain ⟨δ,hδ,hz⟩ := ha.response hij P h γ hf.continuous
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_speed.comp (continuous_extract i j)).continuousAt.eventually
      (gt_mem_nhds (hx.trans_lt hδ))] with X hX
    exact hz X hX
  exact response_regular hP hh γ hf hx

end ParticleFI
end FengWangKac.Boltzmann
