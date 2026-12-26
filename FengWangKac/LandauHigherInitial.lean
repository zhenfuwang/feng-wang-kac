import FengWangKac.LandauHigherEstimates
import FengWangKac.LocalLandauFiniteKernel

/-!
# Lemma 2.7 up to and including the initial time

The proof uses only the finite collection of spatial derivatives in
Proposition 2.6. The convolved coefficient at time zero is constructed
from the density, without imposing the equation at that time.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac
open Ordered Bernstein HigherDiffusion

theorem landau_diffusion_estimates (a : InitialBounds) (m : ℕ) (hm : 0 < m) (L : ℕ → ℝ) :
    ∃ B > (0:ℝ), ∀ u, InitialDensity a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      Jets m (logDensity (u 0)) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ L k * bracket v ^ k) →
      ∀ t, 0 ≤ t → ∀ k, 0 < k → k ≤ m → ∀ v,
        landauDerivativeNorm k (u t) v ≤ B / bracket v ^ (k+1) := by
  obtain ⟨P,hP,hp⟩ := higher_density_estimates a m hm L
  obtain ⟨l,hl,A,hA,_,_,_,_,hg⟩ := LandauUpperTrace.uniform_estimates a
  obtain ⟨B,hB,hb⟩ := landau_higher_derivative m (mul_pos hP hA) hl
  refine ⟨B,hB,?_⟩
  intro u hi hu hs hn hj h₀ t ht
  obtain ⟨σ,h⟩ := hu.exists_frame
  have hd := hp u σ hi h hs hn hj h₀ t ht
  have hf := h.upper_trace hi hs hn
  have hc := hf.local_inputs.continuous t ht
  have hnn := h.nonneg t ht
  have hmass := hf.local_inputs.mass t ht
  have hframe (v : Velocity) := exists_landau_frame (ae_of_all _ hnn)
    (v := v) (fun p => (FiniteCeiling.local_kernel hc hnn hmass v p).1)
  choose S hS using hframe
  refine hb (σ := S) ?_ hS
  have hjet : Jets m (u t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hj.density hi.pos
    exact jets_of_smooth m (smooth_space hs ht)
  refine ⟨?_,mul_pos hP hA,hl,?_⟩
  · intro j hj' J
    exact hjet (List.ofFn J) (by simpa only [List.length_ofFn] using hj')
  intro j hj' J w
  have hgauss := ((hg u hf t ht).1.pointwise_bounds hc w).2
  refine (hd.tuple j hj'.le J w).trans ?_
  have hw := bracket_pos w
  exact (mul_le_mul_of_nonneg_left hgauss (by positivity : 0 ≤ P * bracket w ^ j)).trans_eq
    (by ring)

end FengWangKac
