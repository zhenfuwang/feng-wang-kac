import FengWangKac.BoltzmannHSLwaSmooth
import FengWangKac.BoltzmannHSLwSmooth

/-! # Smooth parameterization of angular samples in configuration space -/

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

/-- A shell with prescribed spectators, center, and relative velocity. -/
def point (i j : Fin n) (V : Configuration n) (u z : Velocity) :=
  replacePair i j V (assemble u z)

theorem point_smooth (i j : Fin n) {V : X → Configuration n} {u z : X → Velocity}
    {m : WithTop ℕ∞} (hV : ContDiff ℝ m V) (hu : ContDiff ℝ m u)
    (hz : ContDiff ℝ m z) : ContDiff ℝ m (fun x => point i j (V x) (u x) (z x)) := by
  refine contDiff_pi.mpr fun k => ?_
  simp only [point,replacePair,assemble]
  split_ifs
  · exact hu.add (contDiff_const.smul hz)
  · exact hu.sub (contDiff_const.smul hz)
  exact contDiff_pi.mp hV k

/-- The incoming axis and the shell parameters vary separately. -/
abbrev Parameters (n : ℕ) :=
  Configuration n × Velocity × ℝ × (Velocity →L[ℝ] Velocity)

def sampled (i j : Fin n) (F : Configuration n → ℝ) (q : Parameters n × Velocity) :=
  F (point i j q.1.1 q.1.2.1 (q.1.2.2.1 • q.1.2.2.2 q.2))

theorem sampled_smooth (i j : Fin n) {m : WithTop ℕ∞} (hf : ContDiff ℝ m F) :
    ContDiff ℝ m (sampled i j F) :=
  hf.comp (point_smooth i j contDiff_fst.fst contDiff_fst.snd.fst
    (contDiff_fst.snd.snd.fst.smul (contDiff_fst.snd.snd.snd.clm_apply contDiff_snd)))

theorem sampled_continuous (i j : Fin n) (hf : Continuous F) :
    Continuous (sampled i j F) :=
  (sampled_smooth i j (contDiff_zero.mpr hf)).continuous

def sample (i j : Fin n) (hf : Continuous F) : C(Parameters n, SphereFunction) :=
  restrictSphere (sampled_continuous i j hf)

theorem sample_apply (i j : Fin n) (hf : Continuous F) (V : Configuration n) (u : Velocity)
    (r : ℝ) (A : Velocity →L[ℝ] Velocity) (e : Direction) :
    sample i j hf (V,u,r,A) e = F (point i j V u (r • A e)) := rfl

theorem sample_smooth (i j : Fin n) (hf : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (sample i j hf.continuous) :=
  restrict_smooth 2 (sampled_continuous i j hf.continuous) (sampled_smooth i j hf)

def sectionOf (i j : Fin n) (hf : Continuous F) (V : Configuration n) (u : Velocity) (r : ℝ) :=
  sample i j hf (V,u,r,1)

theorem section_apply (i j : Fin n) (hf : Continuous F) (V : Configuration n) (u : Velocity)
    (r : ℝ) (e : Direction) :
    sectionOf i j hf V u r e = F (point i j V u (r • (e:Velocity))) := rfl

theorem sample_rotate (i j : Fin n) (hf : Continuous F) (V : Configuration n) (u : Velocity)
    (r : ℝ) (R : Orthogonal) :
    sample i j hf (V,u,r,R.toContinuousLinearEquiv.toContinuousLinearMap) =
      rotate R (sectionOf i j hf V u r) := rfl

end ParticleFI
end FengWangKac.Boltzmann
