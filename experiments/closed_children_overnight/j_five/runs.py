"""Checks for runs.md. Construct witnesses, then check the combined path directly."""
from itertools import permutations
from random import Random

# Internal walks in two strongly connected components, linked by one fixed edge.
# Letter indices specify edges, including two different loops at 0.
EDGES = ((0,0), (0,1), (1,2), (2,0), (2,1), (1,0), (0,0), (1,1))
CROSS = (0,8)
rng = Random(211216)


def connector(x,y):
    if x == y:
        return []
    for i,(a,b) in enumerate(EDGES):
        if (a,b) == (x,y):
            return [i]
    for i,(a,b) in enumerate(EDGES):
        for j,(c,d) in enumerate(EDGES):
            if (a,d)==(x,y) and b==c:
                return [i,j]
    raise AssertionError("not connected")


def through(edges, src, dst):
    """Visit a given sequence of edges in order, adding connecting edges."""
    seq=[]
    f=[]
    for edge in edges:
        a,b=EDGES[edge]
        seq.extend(connector(src,a))
        f.append(len(seq))
        seq.append(edge)
        src=b
    seq.extend(connector(src,dst))
    return seq,f


def witness():
    path=[]
    marks=[{},{}]
    for c in (0,1):
        # Include the same internal edge on both directions in some cases.
        tags=sorted(rng.sample(range(12),rng.randrange(1,6)))
        desired=[1 if k==2 else (5*k+3)%len(EDGES) for k in tags]
        walk,f=through(desired,0,2)
        start=len(path)
        path.extend((c,e) for e in walk)
        for d in (0,1):
            chosen=rng.sample(range(len(tags)),rng.randrange(1,len(tags)+1))
            for i in chosen:
                # The salt distinguishes some requests for the same edge.
                # Numerically increasing keys are in spatial order.
                marks[d][start+f[i]]=(c,(-1 if d else 1)*tags[i],rng.randrange(3))
        if c==0:
            path.append(CROSS)
    return path,marks


def merge_piece(orders, c, d):
    """One half of the walk in component c. All occurrences have preimages."""
    fixed={}
    gaps={}
    remaining=[]
    for j,(path,marks) in enumerate(orders):
        batch=[]
        for i,(slot,e) in enumerate(path):
            if slot!=c or e==8:
                continue
            if i in marks[d]:
                key=marks[d][i]
                gaps.setdefault(key,[]).extend(batch)
                batch=[]
                edge,ids=fixed.setdefault(key,(e,[]))
                assert edge==e
                ids.append((j,i))
            else:
                batch.append((e,[(j,i)]))
        remaining.extend(batch)
    parts=[]
    for key in sorted(fixed,reverse=bool(d)):
        parts.extend(gaps[key])
        parts.append(fixed[key])
    parts.extend(remaining)
    # Each part begins at 0 and ends at 2 for the second half only.
    walks,f=through([e for e,_ in parts],0,2 if d else 0)
    images={idx:f[t] for t,(_,ids) in enumerate(parts) for idx in ids}
    return walks,images


def merge(witnesses):
    joined=[]
    maps=[[{} for _ in witnesses] for d in (0,1)]
    for c in (0,1):
        for d in (0,1):
            w,p=merge_piece(witnesses,c,d)
            for (j,i),k in p.items():
                maps[d][j][i]=len(joined)+k
            joined.extend((c,e) for e in w)
        if c==0:
            for j,(w,_) in enumerate(witnesses):
                for d in (0,1):
                    maps[d][j][w.index(CROSS)]=len(joined)
            joined.append(CROSS)
    return joined,maps


def verify(witnesses, joined, maps):
    # Verify the actual edge walk and embeddings without using the connectors.
    component=vertex=0
    for slot,e in joined:
        assert slot==component
        if e==8:
            assert vertex==2 and component==0
            component,vertex=1,0
        else:
            a,b=EDGES[e]
            assert a==vertex
            vertex=b
    assert (component,vertex)==(1,2)
    seen={}
    shared=opposite=checked=0
    for j,(path,marks) in enumerate(witnesses):
        for d in (0,1):
            f=maps[d][j]
            idx=[f[i] for i in range(len(path))]
            assert idx==sorted(set(idx))
            assert [joined[i] for i in idx]==path
            assert f[path.index(CROSS)]==joined.index(CROSS)
            checked+=len(idx)
            for i,key in marks[d].items():
                opposite+=int(i in marks[1-d] and not d)
                # Minimum in spatial order of the two copies.
                sign=1-2*d
                pos=min(sign*maps[e][j][i] for e in (0,1))
                assert pos==sign*f[i]
                if (d,key) in seen:
                    assert pos==seen[d,key]
                    shared+=1
                seen[d,key]=pos
    for d in (0,1):
        for c in (0,1):
            req=sorted((key,pos) for (direction,key),pos in seen.items()
                       if direction==d and key[0]==c)
            assert [p for _,p in req]==sorted(set(p for _,p in req))
    return shared,opposite,checked


def two_sides():
    n=0
    for k in range(1,6):
        for left in permutations(range(k)):
            for right in permutations(range(k)):
                # Each name receives two distinct occurrences of a loop edge.
                full=left+right[::-1]
                assert tuple(dict.fromkeys(full))==left
                assert tuple(dict.fromkeys(full[::-1]))==right
                n+=1
    print(n,"ordered pairs of permutations")


def joint():
    shared=opposite=checked=total=0
    for m in range(1,9):
        for _ in range(125):
            cases=[witness() for _ in range(m)]
            a,b,c=verify(cases,*merge(cases))
            shared+=a
            opposite+=b
            checked+=c
            total+=1
    assert shared and opposite
    print(total,"joint walks,",shared,"shared keys,",opposite,
          "record occurrences on both sides,",checked,"embedded transitions")


if __name__=='__main__':
    two_sides()
    joint()
