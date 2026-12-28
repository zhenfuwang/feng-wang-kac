import FengWangKac.BoltzmannFisherFolding

/-! # Rotation derivatives of the incoming pair likelihood on an energy shell -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def difference (f : Velocity → ℝ) (p : Pair) :=
  logGradient f p.1 - logGradient f p.2

def rotation (f : Velocity → ℝ) (p : Pair) :=
  cross (incoming p : Velocity) (difference f p)

def component (f : Velocity → ℝ) (p : Pair) :=
  ⟪(incoming p : Velocity),difference f p⟫_ℝ

def shellLog (f : Velocity → ℝ) (s : Shell) (z : Velocity) :=
  logDensity f (s.1 + ((s.2:ℝ)/2) • z) + logDensity f (s.1 - ((s.2:ℝ)/2) • z)

theorem at_pair (s : Shell) (e : Direction) :
    atDirection s e = (s.1 + ((s.2:ℝ)/2) • (e:Velocity),s.1 - ((s.2:ℝ)/2) • (e:Velocity)) := by
  simp only [atDirection,assemble,smul_smul,show (2:ℝ)⁻¹ * s.2 = (s.2:ℝ)/2 by ring]

theorem shell_even (f : Velocity → ℝ) (s : Shell) (z : Velocity) :
    shellLog f s (-z) = shellLog f s z := by
  simp only [shellLog,smul_neg,← sub_eq_add_neg,sub_neg_eq_add,add_comm]

theorem shell_exp (hf : PositiveDensity f) (s : Shell) (e : Direction) :
    exp (shellLog f s e) = product f f (atDirection s e) := by
  rw [shellLog,exp_add,logDensity,logDensity,exp_log (hf.pos _),exp_log (hf.pos _),at_pair]
  rfl

theorem shell_smooth (hf : Datum f C a L) (s : Shell) : ContDiff ℝ 2 (shellLog f s) :=
  (hf.logarithm.comp (contDiff_const.add (contDiff_const.smul contDiff_id))).add
    (hf.logarithm.comp (contDiff_const.sub (contDiff_const.smul contDiff_id)))

theorem shell_gradient (hf : Datum f C a L) (s : Shell) (e : Direction) :
    gradient (shellLog f s) e = ((s.2:ℝ)/2) • difference f (atDirection s e) := by
  let r : ℝ := (s.2:ℝ)/2
  have hd := hf.logarithm.differentiable (by norm_num)
  have hm := (hasFDerivAt_id (𝕜 := ℝ) (e:Velocity)).const_smul r
  have ha := (hd _).hasFDerivAt.comp (e:Velocity) (hm.const_add s.1)
  have hb := (hd _).hasFDerivAt.comp (e:Velocity) (hm.const_sub s.1)
  have h : fderiv ℝ (shellLog f s) (e:Velocity) =
      r • (fderiv ℝ (logDensity f) (s.1 + r • (e:Velocity)) -
        fderiv ℝ (logDensity f) (s.1 - r • (e:Velocity))) := by
    refine (ha.add hb).fderiv.trans ?_
    ext z
    simp [sub_eq_add_neg]
  rw [gradient,h,map_smul,map_sub,difference,at_pair]
  rfl

theorem shell_angular (hf : Datum f C a L) (s : Shell) (e : Direction) :
    angular (shellLog f s) e = ((s.2:ℝ)/2) • rotation f (atDirection s e) := by
  rw [angular,shell_gradient hf,map_smul,rotation,incoming_atDirection]

end Fisher

end FengWangKac.Boltzmann
