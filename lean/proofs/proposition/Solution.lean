-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.Graph.Walks.AmoebaHost

open D5.S3.Combinatorics.Graph.Walks.AmoebaConfinement

theorem wishpool_solution : wishpool_target_prop := by
  intro V inst H hH m l hdegree T hcopy
  let initial : Host := ⟨T.Vertex, T.fintype, T.graph, T.tree⟩
  obtain ⟨S, hcontains, hconfining⟩ :=
    total_confinement V H hH m l hdegree initial hcopy
  let targetS : GurvichKrncVyalyi.Host :=
    ⟨S.Vertex, S.fintype, S.graph, S.tree⟩
  refine ⟨targetS, hcontains, ?_⟩
  rcases hconfining with ⟨hadmits, hdead⟩
  refine ⟨hadmits, ?_⟩
  intro c R i hmin
  let growth : Host := ⟨R.Vertex, R.fintype, R.graph, R.tree⟩
  have hmin' : MinimumGrowth m l (G := S) c (S := growth) i := by
    refine ⟨?_, ?_⟩
    · exact hmin.1
    · intro Q j hext
      exact hmin.2 ⟨Q.Vertex, Q.fintype, Q.graph, Q.tree⟩ j hext
  exact hdead c growth i hmin'
