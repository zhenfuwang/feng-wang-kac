import FengWangKac.BoltzmannHSLwEquation

/-! # Uniform approximation of angular data by Lipschitz functions -/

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

private theorem quasi (f : SphereFunction) (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e d, f e ≤ f d + L * dist e d + ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε he
  let L := (2*‖f‖)/δ
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L,hl,fun e d => ?_⟩
  rcases lt_or_ge (dist e d) δ with h|h
  · have hu := hd h
    rw [Real.dist_eq] at hu
    linarith only [(abs_lt.mp hu).2,mul_nonneg hl (dist_nonneg (x := e) (y := d))]
  have hu := (mul_le_mul_of_nonneg_left h hl)
  have h' : L*δ = 2*‖f‖ := div_mul_cancel₀ _ hδ.ne'
  have h₁ := f.norm_coe_le_norm d
  have h₂ := f.norm_coe_le_norm e
  rw [Real.norm_eq_abs] at h₁ h₂
  linarith only [hu,h',he,(abs_le.mp h₁).1,(abs_le.mp h₂).2]

theorem approximate (f : SphereFunction) (he : 0 < ε) :
    ∃ g : SphereFunction, ∃ L, Modulus g L ∧ ‖f-g‖ ≤ ε := by
  obtain ⟨L,hl,hq⟩ := quasi f he
  have hh (e : Direction) : ∃ d, ∀ σ, f d + L * dist e d ≤ f σ + L * dist e σ := by
    obtain ⟨d,_,hd⟩ := isCompact_univ.exists_isMinOn
      (show (univ : Set Direction).Nonempty from ⟨pole,mem_univ _⟩)
      (show Continuous (fun σ => f σ + L * dist e σ) by fun_prop).continuousOn
    exact ⟨d,fun σ => hd (mem_univ σ)⟩
  choose d hd using hh
  let g e := f (d e) + L * dist e (d e)
  have hv (e s) : g e - g s ≤ L * dist e s := by
    unfold g
    linarith only [hd e (d s),mul_le_mul_of_nonneg_left (dist_triangle e s (d s)) hl]
  have hL (e s) : dist (g e) (g s) ≤ L * dist e s := by
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨hv e s,by rw [dist_comm]; exact hv s e⟩
  have hLip : LipschitzWith ⟨L,hl⟩ g := LipschitzWith.of_dist_le_mul hL
  let G : SphereFunction := ⟨g,hLip.continuous⟩
  refine ⟨G,L,⟨hl,fun e s => ?_⟩,(ContinuousMap.norm_le _ he.le).mpr fun e => ?_⟩
  · rw [← dist_eq_norm,← dist_eq_norm,← Subtype.dist_eq]
    exact hL e s
  rw [Real.norm_eq_abs,ContinuousMap.sub_apply]
  change |f e - (f (d e) + L * dist e (d e))| ≤ ε
  have hi := hd e e
  rw [dist_self,mul_zero,add_zero] at hi
  exact abs_le.mpr ⟨by linarith only [he,hi],by linarith only [hq e (d e)]⟩

end ParticleFI
end FengWangKac.Boltzmann
