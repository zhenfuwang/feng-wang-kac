import FengWangKac.BoltzmannHSLwiSet

/-! # Fisher sublevels are invariant for the full Kac semigroup -/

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

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

theorem step_continuous {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SemilatticeSup ι] [Nonempty ι] {S : ι → Form E}
    (hm : Form.Increasing S) (hh : 0 ≤ h) : Continuous (step S hh) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε,hε,fun y hy => ?_⟩
  refine lt_of_le_of_lt (le_of_tendsto ((step_limit hm hh y).dist (step_limit hm hh x))
    (Eventually.of_forall fun i => ?_)) hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (S i).step_contraction hh _ _

theorem step_trial (hb : First b) (hγ : γ ≤ 0) (hg : Fisher.SphereGap b Λ)
    (hd : γ^2 ≤ 4*Λ) (hij : i ≠ j) (hh : 0 < h) (ha : 0 < a)
    (hf : Core F) (he : SymmetricPair i j F) (hw : Away i j F) (hi : information a F < K) :
    step (single hb.folded hγ i j) hh.le hf.state ∈ trial n a K := by
  have hr := hf.response hb hh γ hij hw
  refine ⟨_,hr,?_,(response_information hb hh hg hd hij hf.regular hf.compact hf.pos hw he ha).trans_lt hi⟩
  exact Lp.ext (hr.ae.trans
    (single_eq_response hb hγ hh hij hf.regular hf.compact hw hf.mem).symm)

local instance : Nonempty CutoffRadiusᵒᵈ := ⟨OrderDual.toDual (radius 1)⟩

theorem step_sublevel (hb : First b) (hγ : γ ≤ 0) (hg : Fisher.SphereGap b Λ)
    (hd : γ^2 ≤ 4*Λ) (hij : i ≠ j) (hh : 0 < h) (ha : 0 < a)
    (hf : Core F) (he : SymmetricPair i j F) (hi : information a F < K) :
    step (single hb.folded hγ i j) hh.le hf.state ∈ sublevel n a K := by
  have hc := step_continuous (single_increasing hb.folded hγ hij) hh.le
  apply isClosed_closure.mem_of_tendsto ((hc.tendsto _).comp (tube_state hf hij))
  filter_upwards [(tube_information hf hij ha).eventually (gt_mem_nhds hi)] with m hm
  exact subset_closure (step_trial hb hγ hg hd hij hh ha (hf.tube i j m) (he.tube m)
    (tube_away i j m F) hm)

def averagePair (i j : Fin n) (x : State n) :=
  (1/2:ℝ) • x + (1/2:ℝ) • (perm (Equiv.swap i j) x)

theorem averagePair_fixed (he : ExchangeableDensity x) (i j : Fin n) : averagePair i j x = x := by
  rw [averagePair,(exchangeable_iff x).mp he,← add_smul,
    show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

theorem sublevel_stable (hb : First b) (hγ : γ ≤ 0) (hg : Fisher.SphereGap b Λ)
    (hd : γ^2 ≤ 4*Λ) (ha : 0 < a) : Stable hb.folded hγ (sublevel n a K) := by
  intro i j hij h hh x hx he
  let ρ := Equiv.swap i j
  have hav : Continuous (averagePair i j) :=
    (continuous_const.smul continuous_id).add (continuous_const.smul (perm ρ).continuous)
  have hc := step_continuous (single_increasing hb.folded hγ hij) hh.le
  have hm : MapsTo (step (single hb.folded hγ i j) hh.le ∘ averagePair i j)
      (trial n a K) (sublevel n a K) := by
    rintro _ ⟨F,hf,rfl,hi⟩
    have hl : (0:ℝ) ≤ 1/2 := by norm_num
    have hs : (1/2:ℝ)+1/2 = 1 := by norm_num
    have hp := hf.permuted ρ
    change step _ _ ((1/2:ℝ) • hf.state + (1/2:ℝ) • (perm ρ hf.state)) ∈ _
    rw [← hf.state_permuted ρ,← hf.mix_state hp hl hl]
    refine step_sublevel hb hγ hg hd hij hh ha (hf.mix hp hl hl) ?_
      ((hf.information_mix hp hl hl hs ha).trans_lt
        (strict_mix hi ((information_permuted F ρ a).trans_lt hi) hl hl hs))
    intro V
    have hu : relabel ρ (V ∘ Equiv.swap i j) = V := by
      funext k
      change V (Equiv.swap i j (Equiv.swap i j k)) = V k
      simp
    simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply,hu]
    exact add_comm _ _
  have hx' := hm.closure_left (hc.comp hav) isClosed_closure hx
  rwa [Function.comp_apply,averagePair_fixed he] at hx'

/-- Full non-cutoff propagation of each shifted information sublevel. -/
theorem evolution_sublevel (hn : 2 ≤ n) (hb : First b) (hγ : γ ≤ 0)
    (hg : Fisher.SphereGap b Λ) (hd : γ^2 ≤ 4*Λ) (ha : 0 < a)
    (ht : 0 ≤ t) (hx : x ∈ sublevel n a K) (he : ExchangeableDensity x) :
    evolution hn hb.folded hγ t x ∈ sublevel n a K :=
  evolution_mem hn hb.folded hγ isClosed_closure (sublevel_convex ha)
    sublevel_permuted (sublevel_stable hb hγ hg hd ha) ht hx he

end ParticleFI
end FengWangKac.Boltzmann
