import FengWangKac.BoltzmannHSLwfProfile

/-! # Fisher comparison of all modes at fixed center and relative speed -/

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

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

variable {Y : Displacement n}

def amount (i j : Fin n) (hf : ContDiff ℝ 2 F) (a : ℝ) (V : Configuration n)
    (u : Velocity) (r : ℝ) (Y : Displacement n) :=
  scalarFI (shiftedSection i j hf a V u r) (vary i j hf V u r Y)

def relativeAmount (i j : Fin n) (hf : ContDiff ℝ 2 F) (a : ℝ) (V : Configuration n)
    (u : Velocity) (r : ℝ) :=
  amount i j hf a V u r outward + (r^2)⁻¹ * ∑ k, amount i j hf a V u r (spin k)

def budget (i j : Fin n) (hf : ContDiff ℝ 2 F) (a : ℝ) (V : Configuration n)
    (u : Velocity) (r : ℝ) :=
  (∑ ℓ ∈ (Finset.univ.erase i).erase j, ∑ k, amount i j hf a V u r (other ℓ k)) +
    (1/2:ℝ) * (∑ k, amount i j hf a V u r (central k)) + 2 * relativeAmount i j hf a V u r

theorem Related.simple (H : Related b h γ i j F G) (hb : First b) (hh : 0 < h)
    (hf : ∀ V, 0 ≤ F V) (hg : ∀ V, 0 ≤ G V) (ha : 0 < a)
    (V : Configuration n) (u : Velocity) (hr : 0 < r) (hy : Y.2.2.1 = 0) :
    amount i j H.right a V u r Y ≤ amount i j H.left a V u r Y := by
  have hd := H.varies hb hh V u hr Y a
  rw [hy,zero_mul] at hd
  exact scalar_decrease hb (mul_pos hh (Real.rpow_pos_of_pos hr γ))
    (shifted_positive H.right ha hg _ _ _ _ _) (shifted_positive H.left ha hf _ _ _ _ _) hd

theorem Related.relative (H : Related b h γ i j F G) (hb : First b) (hh : 0 < h)
    (hgap : SphereGap b Λ) (hγ : γ^2 ≤ 4*Λ) (hij : i ≠ j) (he : SymmetricPair i j G)
    (hf : ∀ V, 0 ≤ F V) (hg : ∀ V, 0 ≤ G V) (ha : 0 < a)
    (V : Configuration n) (u : Velocity) (hr : 0 < r) :
    relativeAmount i j H.right a V u r ≤ relativeAmount i j H.left a V u r := by
  refine relative_comparison hb hgap hγ (mul_pos hh (Real.rpow_pos_of_pos hr γ)) hr
    (shifted_positive H.right ha hg i j V u r) (shifted_positive H.left ha hf i j V u r)
    (profile_smooth H.right ha hg i j V u r) (profile_even hij he a V u r)
    (profile_exp H.right ha hg i j V u r) (profile_rotation H.right ha hg i j V u r)
    (X₀ := fun k => vary i j H.right V u r (spin k))
    (Y₀ := fun k => vary i j H.left V u r (spin k))
    (x₀ := vary i j H.right V u r outward)
    (y₀ := vary i j H.left V u r outward) (fun k => ?_) ?_
  · simpa only [spin,zero_mul] using H.varies hb hh V u hr (spin k) a
  simpa only [outward,one_mul] using H.varies hb hh V u hr outward a

theorem Related.budget_le (H : Related b h γ i j F G) (hb : First b) (hh : 0 < h)
    (hgap : SphereGap b Λ) (hγ : γ^2 ≤ 4*Λ) (hij : i ≠ j) (he : SymmetricPair i j G)
    (hf : ∀ V, 0 ≤ F V) (hg : ∀ V, 0 ≤ G V) (ha : 0 < a)
    (V : Configuration n) (u : Velocity) (hr : 0 < r) :
    budget i j H.right a V u r ≤ budget i j H.left a V u r := by
  have hs {Y : Displacement n} := H.simple (Y := Y) hb hh hf hg ha V u hr
  exact add_le_add (add_le_add
    (Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun k _ => hs (Y := other ℓ k) rfl)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      hs (Y := central k) rfl) (by norm_num)))
    (mul_le_mul_of_nonneg_left
      (H.relative hb hh hgap hγ hij he hf hg ha V u hr) (by norm_num))

end ParticleFI
end FengWangKac.Boltzmann
