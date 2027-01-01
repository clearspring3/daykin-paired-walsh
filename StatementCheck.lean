import Daykin

-- Restate the original problem on Fin n without using any Daykin definitions.
theorem bound_on_fin (n : ℕ) (hn : 0 < n) (F : Finset (Finset (Fin n)))
    (miss : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∃ j : Fin n, j ∉ A ∧ j ∉ B ∧ j ∉ C) :
    ∃ i : Fin n, ((F.filter (fun A => i ∈ A)).card : ℝ) / 2^n ≤
      2 * Real.sqrt 2 - 11/4 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B ∪ C ≠ Finset.univ := by
    intro A ha B hb C hc he
    obtain ⟨j,h1,h2,h3⟩ := miss A ha B hb C hc
    have hj : j ∈ A ∪ B ∪ C := he.symm ▸ Finset.mem_univ j
    simp [h1,h2,h3] at hj
  obtain ⟨i,hi⟩ := Daykin.three_union F h
  refine ⟨i,(div_le_iff₀ (by positivity)).mpr ?_⟩
  simpa using hi

#print axioms bound_on_fin
