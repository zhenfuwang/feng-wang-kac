import FengWangKac.RotationExpansion
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Approximation by even coordinate polynomials

Restrict the coordinate algebra to continuous functions, apply the
Stone-Weierstrass theorem on the compact support and its reflection,
and symmetrize the polynomial. No approximation of derivatives is needed.
-/

noncomputable section
open MeasureTheory Set

namespace FengWangKac.Rotation.Spectral

def polynomialAlgebra : Subalgebra ℝ C(Velocity, ℝ) :=
  coordinateAlgebra.comap (ContinuousMap.coeFnAlgHom ℝ)

theorem separates : polynomialAlgebra.SeparatesPoints := by
  intro x y hxy
  have hx : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (by ext i; exact h i)
  obtain ⟨i,hi⟩ := hx
  let g : C(Velocity,ℝ) := ⟨fun v => v i, PiLp.continuous_apply 2 _ i⟩
  refine ⟨fun v => v i,⟨g,?_,rfl⟩,hi⟩
  change (fun v : Velocity => v i) ∈ coordinateAlgebra
  exact Algebra.subset_adjoin (Set.mem_range_self i)

def symmPart (p : Velocity → ℝ) (x : Velocity) := (p x + p (-x)) / 2

variable {ρ u : Velocity → ℝ}

theorem approx (h : Weight ρ) (hu : Continuous u) (he : ∀ x, u (-x) = u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ coordinateAlgebra, ∀ x ∈ tsupport ρ, |u x - symmPart p x| ≤ ε := by
  have hk : IsCompact (tsupport ρ ∪ (fun x : Velocity => -x) '' tsupport ρ) :=
    h.compact.union (h.compact.image continuous_neg)
  obtain ⟨g,hg,hg'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates ⟨u,hu⟩ hk hε
  refine ⟨g,hg,fun x hx => ?_⟩
  have h₁ : |g x - u x| < ε := by
    simpa only [Real.norm_eq_abs,ContinuousMap.coe_mk] using hg' x (Or.inl hx)
  have h₂ : |g (-x) - u x| < ε := by
    simpa only [Real.norm_eq_abs,ContinuousMap.coe_mk,he x] using
      hg' (-x) (Or.inr ⟨x,hx,rfl⟩)
  obtain ⟨ha,hb⟩ := abs_lt.mp h₁
  obtain ⟨hc,hd⟩ := abs_lt.mp h₂
  unfold symmPart
  exact abs_le.mpr ⟨by linarith only [hb,hd],by linarith only [ha,hc]⟩

end FengWangKac.Rotation.Spectral
